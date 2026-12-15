/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Basic.Real.Pointwise
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Math3.N1.Ch05Continuity
import Math3.N1.Ch06Intervals

/-!
# N1 Chapter 10: The Riemann integral

This module states and proves the results of Chapter 10 of the volume N1. It defines the
integral of Darboux from scratch and does not use Mathlib's integral, except to show at the end
that the two integrals agree.

* A partition of `[a, b]` is a finite set `P : Finset ℝ` of points of `[a, b]` that contains
  `a` and `b`. The piece with the left end `x` is `[x, riNext P x]`, where `riNext P x` is the
  next point of `P`. The last point `b` has `riNext P b = b`, a piece of width `0`.
* `riLowerSum f P` and `riUpperSum f P` are the lower and upper sums, built from the infimum
  `riInf f x y` and the supremum `riSup f x y` of `f` on a piece. Refinements move the sums
  together, and each lower sum is at most each upper sum.
* `riLowerIntegral f a b` and `riUpperIntegral f a b` are the supremum of the lower sums and the
  infimum of the upper sums. `RiIntegrable f a b` says that `f` is bounded and that the two
  agree, and `riIntegral f a b` is the common value. Riemann's criterion and limits along a
  sequence of partitions.
* Monotone functions and continuous functions are integrable. The rules of the integral:
  linearity, additivity over intervals, order and the absolute value.
* The mean value theorems for integrals, and the positive integral of a continuous function
  that is positive at one point.
* Riemann sums `riRiemannSum f P t` with tags `t`, the mesh `riMesh P`, and the theorem that
  Riemann sums with small mesh converge to the integral. Dirichlet's function has no integral.
* For a continuous function, or more generally an integrable function that Mathlib can
  integrate, `riIntegral f a b` equals Mathlib's `∫ x in a..b, f x`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.N1

open Set Filter Topology
open scoped Pointwise

/-! ### The next point of a finite set -/

/-- The next point of `P` after `x`: the least point of `P` above `x`, or `x` itself when no
point of `P` lies above `x`. -/
noncomputable def riNext (P : Finset ℝ) (x : ℝ) : ℝ :=
  if h : (P.filter (x < ·)).Nonempty then (P.filter (x < ·)).min' h else x

theorem riNext_spec {P : Finset ℝ} {x : ℝ} (h : ∃ z ∈ P, x < z) :
    riNext P x ∈ P ∧ x < riNext P x ∧ ∀ z ∈ P, x < z → riNext P x ≤ z := by
  have hne : (P.filter (x < ·)).Nonempty := by
    obtain ⟨z, hz, hxz⟩ := h
    exact ⟨z, Finset.mem_filter.mpr ⟨hz, hxz⟩⟩
  have hmem := Finset.min'_mem _ hne
  rw [Finset.mem_filter] at hmem
  have e : riNext P x = (P.filter (x < ·)).min' hne := by
    unfold riNext
    split_ifs
    rfl
  rw [e]
  exact ⟨hmem.1, hmem.2, fun z hz hxz =>
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hz, hxz⟩)⟩

theorem riNext_of_forall_le {P : Finset ℝ} {x : ℝ} (h : ∀ z ∈ P, z ≤ x) : riNext P x = x := by
  have hne : ¬(P.filter (x < ·)).Nonempty := by
    rintro ⟨z, hz⟩
    rw [Finset.mem_filter] at hz
    exact absurd (h z hz.1) (not_le.mpr hz.2)
  unfold riNext
  split_ifs
  rfl

theorem le_riNext (P : Finset ℝ) (x : ℝ) : x ≤ riNext P x := by
  by_cases h : ∃ z ∈ P, x < z
  · exact (riNext_spec h).2.1.le
  · push Not at h
    rw [riNext_of_forall_le h]

theorem riNext_mem {P : Finset ℝ} {x : ℝ} (hx : x ∈ P) : riNext P x ∈ P := by
  by_cases h : ∃ z ∈ P, x < z
  · exact (riNext_spec h).1
  · push Not at h
    rwa [riNext_of_forall_le h]

theorem riNext_le {P : Finset ℝ} {x z : ℝ} (hz : z ∈ P) (hxz : x < z) : riNext P x ≤ z :=
  (riNext_spec ⟨z, hz, hxz⟩).2.2 z hz hxz

theorem riNext_eq {P : Finset ℝ} {x y : ℝ} (hy : y ∈ P) (hxy : x < y)
    (h : ∀ z ∈ P, x < z → y ≤ z) : riNext P x = y :=
  le_antisymm (riNext_le hy hxy)
    (h _ (riNext_spec ⟨y, hy, hxy⟩).1 (riNext_spec ⟨y, hy, hxy⟩).2.1)

theorem riNext_congr {P Q : Finset ℝ} {x : ℝ} (h : P.filter (x < ·) = Q.filter (x < ·)) :
    riNext P x = riNext Q x := by
  simp only [riNext, h]

/-! ### Partitions -/

/-- Partition of an interval: a partition of `[a, b]` is a finite set `P = {x₀, x₁, …, xₙ}` of
points with `a = x₀ < x₁ < x₂ < ⋯ < xₙ = b`. The intervals `[xₖ₋₁, xₖ]` for `k = 1, …, n` are
the pieces of `P`, and `Δxₖ = xₖ - xₖ₋₁` is the width of the `k`-th piece.

In Lean: a partition is a finite set of points of `[a, b]` that contains `a` and `b`; its
points in increasing order are `x₀ < ⋯ < xₙ`. The piece with the left end `x ∈ P` is
`[x, riNext P x]`. The last point has `riNext P b = b`, a piece of width `0` that adds nothing
to the sums below. -/
@[book "def:ri-partition"]
def RiIsPartition (a b : ℝ) (P : Finset ℝ) : Prop :=
  a ∈ P ∧ b ∈ P ∧ ∀ x ∈ P, x ∈ Icc a b

theorem RiIsPartition.le {a b : ℝ} {P : Finset ℝ} (hP : RiIsPartition a b P) : a ≤ b :=
  (hP.2.2 a hP.1).2

theorem RiIsPartition.nonempty {a b : ℝ} {P : Finset ℝ} (hP : RiIsPartition a b P) :
    P.Nonempty :=
  ⟨a, hP.1⟩

theorem RiIsPartition.next_mem {a b : ℝ} {P : Finset ℝ} (hP : RiIsPartition a b P) {x : ℝ}
    (hx : x ∈ P) : riNext P x ∈ Icc a b :=
  hP.2.2 _ (riNext_mem hx)

theorem RiIsPartition.piece_subset {a b : ℝ} {P : Finset ℝ} (hP : RiIsPartition a b P) {x : ℝ}
    (hx : x ∈ P) : Icc x (riNext P x) ⊆ Icc a b :=
  Icc_subset_Icc (hP.2.2 x hx).1 (hP.next_mem hx).2

/-- The two points `a` and `b` make a partition of `[a, b]`. -/
theorem riIsPartition_pair {a b : ℝ} (hab : a ≤ b) : RiIsPartition a b {a, b} := by
  refine ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
    fun x hx => ?_⟩
  rcases Finset.mem_insert.mp hx with h | h
  · rw [h]
    exact ⟨le_rfl, hab⟩
  · rw [Finset.mem_singleton.mp h]
    exact ⟨hab, le_rfl⟩

theorem RiIsPartition.pair_subset {a b : ℝ} {P : Finset ℝ} (hP : RiIsPartition a b P) :
    ({a, b} : Finset ℝ) ⊆ P :=
  Finset.insert_subset_iff.mpr ⟨hP.1, Finset.singleton_subset_iff.mpr hP.2.1⟩

theorem RiIsPartition.insert {a b : ℝ} {P : Finset ℝ} (hP : RiIsPartition a b P) {y : ℝ}
    (hy : y ∈ Icc a b) : RiIsPartition a b (insert y P) := by
  refine ⟨Finset.mem_insert_of_mem hP.1, Finset.mem_insert_of_mem hP.2.1, fun x hx => ?_⟩
  rcases Finset.mem_insert.mp hx with h | h
  · rw [h]
    exact hy
  · exact hP.2.2 x h

theorem RiIsPartition.union {a b : ℝ} {P Q : Finset ℝ} (hP : RiIsPartition a b P)
    (hQ : RiIsPartition a b Q) : RiIsPartition a b (P ∪ Q) := by
  refine ⟨Finset.mem_union_left _ hP.1, Finset.mem_union_left _ hP.2.1, fun x hx => ?_⟩
  rcases Finset.mem_union.mp hx with h | h
  · exact hP.2.2 x h
  · exact hQ.2.2 x h

/-- The sum `g(x₀, x₁) + g(x₁, x₂) + ⋯ + g(xₙ₋₁, xₙ)` over the pieces of `P`. -/
noncomputable def riPieceSum (P : Finset ℝ) (g : ℝ → ℝ → ℝ) : ℝ :=
  ∑ x ∈ P, g x (riNext P x)

/-- One point more: the point `y` falls inside the piece `[u, v]` of `Q`, which becomes the two
pieces `[u, y]` and `[y, v]`. All other pieces stay. -/
theorem riNext_insert {a b : ℝ} {Q : Finset ℝ} (hQ : RiIsPartition a b Q) {y : ℝ}
    (hy : y ∈ Icc a b) (hyQ : y ∉ Q) :
    ∃ u ∈ Q, u < y ∧ y < riNext Q u ∧ riNext Q u ∈ Q ∧
      riNext (insert y Q) y = riNext Q u ∧ riNext (insert y Q) u = y ∧
      ∀ z ∈ Q, z ≠ u → riNext (insert y Q) z = riNext Q z := by
  have hay : a < y := lt_of_le_of_ne hy.1 (fun h => hyQ (h ▸ hQ.1))
  have hyb : y < b := lt_of_le_of_ne hy.2 (fun h => hyQ (h ▸ hQ.2.1))
  have hne : (Q.filter (· < y)).Nonempty := ⟨a, Finset.mem_filter.mpr ⟨hQ.1, hay⟩⟩
  obtain ⟨u, hu, hmax⟩ : ∃ u, (u ∈ Q ∧ u < y) ∧ ∀ z ∈ Q, z < y → z ≤ u :=
    ⟨(Q.filter (· < y)).max' hne, Finset.mem_filter.mp (Finset.max'_mem _ hne),
      fun z hz hzy => Finset.le_max' (Q.filter (· < y)) z (Finset.mem_filter.mpr ⟨hz, hzy⟩)⟩
  have hspec := riNext_spec (P := Q) (x := u) ⟨b, hQ.2.1, hu.2.trans hyb⟩
  have hyv : y < riNext Q u := by
    rcases lt_trichotomy (riNext Q u) y with h | h | h
    · exact absurd (hmax _ hspec.1 h) (not_le.mpr hspec.2.1)
    · exact absurd (h ▸ hspec.1) hyQ
    · exact h
  refine ⟨u, hu.1, hu.2, hyv, hspec.1, ?_, ?_, ?_⟩
  · apply riNext_eq (Finset.mem_insert_of_mem hspec.1) hyv
    intro z hz hyz
    rcases Finset.mem_insert.mp hz with h | h
    · rw [h] at hyz
      exact absurd hyz (lt_irrefl _)
    · exact hspec.2.2 z h (hu.2.trans hyz)
  · apply riNext_eq (Finset.mem_insert_self y Q) hu.2
    intro z hz huz
    rcases Finset.mem_insert.mp hz with h | h
    · rw [h]
    · by_contra hzy
      push Not at hzy
      exact absurd (hmax z h hzy) (not_le.mpr huz)
  · intro z hz hzu
    by_cases hzy : z < y
    · have hzu' : z < u := lt_of_le_of_ne (hmax z hz hzy) hzu
      have hz2 := riNext_spec (P := Q) (x := z) ⟨u, hu.1, hzu'⟩
      apply riNext_eq (Finset.mem_insert_of_mem hz2.1) hz2.2.1
      intro w hw hzw
      rcases Finset.mem_insert.mp hw with h | h
      · rw [h]
        exact (hz2.2.2 u hu.1 hzu').trans hu.2.le
      · exact hz2.2.2 w h hzw
    · apply riNext_congr
      simp [Finset.filter_insert, hzy]

/-- A sum over the pieces after one more point: the term of `[u, v]` is replaced by the terms
of `[u, y]` and `[y, v]`. No new piece is wider than an old one. -/
theorem riPieceSum_insert {a b : ℝ} {Q : Finset ℝ} (hQ : RiIsPartition a b Q) {y : ℝ}
    (hy : y ∈ Icc a b) (hyQ : y ∉ Q) :
    ∃ u ∈ Q, u < y ∧ y < riNext Q u ∧ riNext Q u ∈ Q ∧
      (∀ z ∈ insert y Q, ∃ w ∈ Q, riNext (insert y Q) z - z ≤ riNext Q w - w) ∧
      ∀ g : ℝ → ℝ → ℝ, riPieceSum (insert y Q) g =
        riPieceSum Q g - g u (riNext Q u) + g u y + g y (riNext Q u) := by
  obtain ⟨u, hu, huy, hyv, hv, h1, h2, h3⟩ := riNext_insert hQ hy hyQ
  refine ⟨u, hu, huy, hyv, hv, fun z hz => ?_, fun g => ?_⟩
  · rcases Finset.mem_insert.mp hz with h | hz
    · rw [h, h1]
      exact ⟨u, hu, by linarith⟩
    · by_cases hzu : z = u
      · rw [hzu, h2]
        exact ⟨u, hu, by linarith⟩
      · rw [h3 z hz hzu]
        exact ⟨z, hz, le_rfl⟩
  · have e1 : g u (riNext (insert y Q) u) + ∑ x ∈ Q.erase u, g x (riNext (insert y Q) x) =
        ∑ x ∈ Q, g x (riNext (insert y Q) x) :=
      Finset.add_sum_erase Q (fun x => g x (riNext (insert y Q) x)) hu
    rw [h2] at e1
    have e2 : g u (riNext Q u) + ∑ x ∈ Q.erase u, g x (riNext Q x) =
        ∑ x ∈ Q, g x (riNext Q x) :=
      Finset.add_sum_erase Q (fun x => g x (riNext Q x)) hu
    have e3 : ∑ x ∈ Q.erase u, g x (riNext (insert y Q) x) =
        ∑ x ∈ Q.erase u, g x (riNext Q x) :=
      Finset.sum_congr rfl fun z hz => by
        rw [h3 z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz)]
    simp only [riPieceSum, Finset.sum_insert hyQ, h1]
    linarith

/-- Induction over the points of a refinement: a property of partitions that holds for `Q` and
survives the insertion of one point holds for each partition that contains `Q`. -/
theorem ri_insert_induction {a b : ℝ} {Q : Finset ℝ} (hQ : RiIsPartition a b Q)
    (p : Finset ℝ → Prop) (h0 : p Q)
    (hstep : ∀ R y, RiIsPartition a b R → Q ⊆ R → y ∈ Icc a b → y ∉ R → p R →
      p (insert y R))
    {P : Finset ℝ} (hP : RiIsPartition a b P) (hQP : Q ⊆ P) : p P := by
  have key : ∀ s : Finset ℝ, (∀ x ∈ s, x ∈ Icc a b) → p (Q ∪ s) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simpa using h0
    | insert y s hys ih =>
      intro hs
      have hs' : ∀ x ∈ s, x ∈ Icc a b := fun x hx => hs x (Finset.mem_insert_of_mem hx)
      have hR : RiIsPartition a b (Q ∪ s) :=
        ⟨Finset.mem_union_left _ hQ.1, Finset.mem_union_left _ hQ.2.1, fun x hx => by
          rcases Finset.mem_union.mp hx with h | h
          · exact hQ.2.2 x h
          · exact hs' x h⟩
      rw [Finset.union_insert]
      by_cases hy : y ∈ Q ∪ s
      · rw [Finset.insert_eq_of_mem hy]
        exact ih hs'
      · exact hstep _ y hR Finset.subset_union_left (hs y (Finset.mem_insert_self y s)) hy
          (ih hs')
  have := key (P \ Q) (fun x hx => hP.2.2 x (Finset.sdiff_subset hx))
  rwa [Finset.union_sdiff_of_subset hQP] at this

/-- A sum over the pieces telescopes when the terms add up over adjacent pieces. -/
theorem riPieceSum_telescope {a b : ℝ} {P : Finset ℝ} (hP : RiIsPartition a b P)
    {g : ℝ → ℝ → ℝ} (h0 : ∀ x, g x x = 0)
    (hadd : ∀ u y v, a ≤ u → u < y → y < v → v ≤ b → g u v = g u y + g y v) :
    riPieceSum P g = g a b := by
  have hab := hP.le
  refine ri_insert_induction (riIsPartition_pair hab) (fun R => riPieceSum R g = g a b) ?_ ?_
    hP hP.pair_subset
  · rcases hab.lt_or_eq with h | h
    · have hna : riNext {a, b} a = b :=
        riNext_eq (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) h fun z hz haz => by
          rcases Finset.mem_insert.mp hz with h' | h'
          · rw [h'] at haz
            exact absurd haz (lt_irrefl _)
          · rw [Finset.mem_singleton.mp h']
      have hnb : riNext {a, b} b = b := riNext_of_forall_le fun z hz => by
        rcases Finset.mem_insert.mp hz with h' | h'
        · rw [h']
          exact h.le
        · rw [Finset.mem_singleton.mp h']
      simp only [riPieceSum]
      rw [Finset.sum_pair h.ne, hna, hnb, h0, add_zero]
    · subst h
      simp only [riPieceSum, Finset.insert_eq_self.mpr (Finset.mem_singleton_self a),
        Finset.sum_singleton]
      rw [riNext_of_forall_le fun z hz => (Finset.mem_singleton.mp hz).le]
  · intro R y hR _ hy hyR ih
    obtain ⟨u, hu, huy, hyv, hv, -, hsum⟩ := riPieceSum_insert hR hy hyR
    rw [hsum g, ih, hadd u y _ (hR.2.2 u hu).1 huy hyv (hR.2.2 _ hv).2]
    ring

/-- The widths of the pieces add up to the length of the interval:
`Δx₁ + ⋯ + Δxₙ = b - a`. -/
theorem riPieceSum_width {a b : ℝ} {P : Finset ℝ} (hP : RiIsPartition a b P) :
    riPieceSum P (fun x y => y - x) = b - a :=
  riPieceSum_telescope hP (fun x => sub_self x) fun u y v _ _ _ _ => by ring

/-- A sum over the pieces splits at a point `c` of the partition. -/
theorem riPieceSum_split {c : ℝ} {P : Finset ℝ} (hc : c ∈ P)
    {g : ℝ → ℝ → ℝ} (h0 : g c c = 0) :
    riPieceSum P g = riPieceSum (P.filter (· ≤ c)) g + riPieceSum (P.filter (c ≤ ·)) g := by
  have hle : ∑ x ∈ P.filter (· ≤ c), g x (riNext (P.filter (· ≤ c)) x) =
      ∑ x ∈ P.filter (· < c), g x (riNext P x) := by
    have hset : P.filter (· ≤ c) = insert c (P.filter (· < c)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hz, hzc⟩
        rcases hzc.lt_or_eq with h | h
        · exact Or.inr ⟨hz, h⟩
        · exact Or.inl h
      · rintro (h | ⟨hz, hzc⟩)
        · rw [h]
          exact ⟨hc, le_rfl⟩
        · exact ⟨hz, hzc.le⟩
    have hcn : c ∉ P.filter (· < c) := by simp
    rw [hset, Finset.sum_insert hcn, ← hset,
      riNext_of_forall_le fun z hz => (Finset.mem_filter.mp hz).2, h0, zero_add]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_filter] at hx
    have hs := riNext_spec (P := P) (x := x) ⟨c, hc, hx.2⟩
    rw [riNext_eq (P := P.filter (· ≤ c)) (y := riNext P x)
      (Finset.mem_filter.mpr ⟨hs.1, riNext_le hc hx.2⟩) hs.2.1
      fun z hz hxz => hs.2.2 z (Finset.mem_filter.mp hz).1 hxz]
  have hge : ∑ x ∈ P.filter (c ≤ ·), g x (riNext (P.filter (c ≤ ·)) x) =
      ∑ x ∈ P.filter (fun x => ¬x < c), g x (riNext P x) := by
    have hset : P.filter (c ≤ ·) = P.filter (fun x => ¬x < c) := by
      ext z
      simp
    rw [← hset]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mem_filter] at hx
    rw [riNext_congr]
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hz, _⟩, hxz⟩
      exact ⟨hz, hxz⟩
    · rintro ⟨hz, hxz⟩
      exact ⟨⟨hz, hx.2.trans hxz.le⟩, hxz⟩
  simp only [riPieceSum]
  rw [hle, hge, Finset.sum_filter_add_sum_filter_not]

theorem RiIsPartition.filter_le {a b c : ℝ} {P : Finset ℝ} (hP : RiIsPartition a b P)
    (hc : c ∈ P) : RiIsPartition a c (P.filter (· ≤ c)) :=
  ⟨Finset.mem_filter.mpr ⟨hP.1, (hP.2.2 c hc).1⟩, Finset.mem_filter.mpr ⟨hc, le_rfl⟩,
    fun x hx => ⟨(hP.2.2 x (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩⟩

theorem RiIsPartition.filter_ge {a b c : ℝ} {P : Finset ℝ} (hP : RiIsPartition a b P)
    (hc : c ∈ P) : RiIsPartition c b (P.filter (c ≤ ·)) :=
  ⟨Finset.mem_filter.mpr ⟨hc, le_rfl⟩, Finset.mem_filter.mpr ⟨hP.2.1, (hP.2.2 c hc).2⟩,
    fun x hx => ⟨(Finset.mem_filter.mp hx).2, (hP.2.2 x (Finset.mem_filter.mp hx).1).2⟩⟩

/-- Two partitions of `[a, c]` and `[c, b]` together make a partition of `[a, b]`, and the
split at `c` gives them back. -/
theorem riIsPartition_join {a b c : ℝ} {P₁ P₂ : Finset ℝ} (h₁ : RiIsPartition a c P₁)
    (h₂ : RiIsPartition c b P₂) :
    RiIsPartition a b (P₁ ∪ P₂) ∧ c ∈ P₁ ∪ P₂ ∧ (P₁ ∪ P₂).filter (· ≤ c) = P₁ ∧
      (P₁ ∪ P₂).filter (c ≤ ·) = P₂ := by
  have hac := h₁.le
  have hcb := h₂.le
  refine ⟨⟨Finset.mem_union_left _ h₁.1, Finset.mem_union_right _ h₂.2.1, fun x hx => ?_⟩,
    Finset.mem_union_left _ h₁.2.1, ?_, ?_⟩
  · rcases Finset.mem_union.mp hx with h | h
    · exact ⟨(h₁.2.2 x h).1, (h₁.2.2 x h).2.trans hcb⟩
    · exact ⟨hac.trans (h₂.2.2 x h).1, (h₂.2.2 x h).2⟩
  · ext z
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hzc⟩
      · exact h
      · rw [le_antisymm hzc (h₂.2.2 z h).1]
        exact h₁.2.1
    · intro h
      exact ⟨Or.inl h, (h₁.2.2 z h).2⟩
  · ext z
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h | h, hcz⟩
      · rw [← le_antisymm hcz (h₁.2.2 z h).2]
        exact h₂.1
      · exact h
    · intro h
      exact ⟨Or.inr h, (h₂.2.2 z h).1⟩

/-! ### Infimum and supremum on a piece -/

/-- A function is bounded on `[a, b]`: there is a number `B` with `|f(x)| ≤ B` for all
`x ∈ [a, b]`. -/
def RiBounded (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ B, ∀ x ∈ Icc a b, |f x| ≤ B

theorem RiBounded.mono {f : ℝ → ℝ} {a b c d : ℝ} (hf : RiBounded f a b)
    (h : Icc c d ⊆ Icc a b) : RiBounded f c d := by
  obtain ⟨B, hB⟩ := hf
  exact ⟨B, fun x hx => hB x (h hx)⟩

/-- The infimum `m = inf {f(x) : x ∈ [x, y]}` of `f` on a piece `[x, y]`. -/
noncomputable def riInf (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  sInf (f '' Icc x y)

/-- The supremum `M = sup {f(x) : x ∈ [x, y]}` of `f` on a piece `[x, y]`. -/
noncomputable def riSup (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  sSup (f '' Icc x y)

theorem ri_bddBelow {f : ℝ → ℝ} {s : Set ℝ} {B : ℝ} (hB : ∀ z ∈ s, |f z| ≤ B) :
    BddBelow (f '' s) :=
  ⟨-B, by
    rintro _ ⟨z, hz, rfl⟩
    exact (abs_le.mp (hB z hz)).1⟩

theorem ri_bddAbove {f : ℝ → ℝ} {s : Set ℝ} {B : ℝ} (hB : ∀ z ∈ s, |f z| ≤ B) :
    BddAbove (f '' s) :=
  ⟨B, by
    rintro _ ⟨z, hz, rfl⟩
    exact (abs_le.mp (hB z hz)).2⟩

theorem riInf_le {f : ℝ → ℝ} {x y B z : ℝ} (hB : ∀ w ∈ Icc x y, |f w| ≤ B)
    (hz : z ∈ Icc x y) : riInf f x y ≤ f z :=
  csInf_le (ri_bddBelow hB) (mem_image_of_mem f hz)

theorem le_riSup {f : ℝ → ℝ} {x y B z : ℝ} (hB : ∀ w ∈ Icc x y, |f w| ≤ B)
    (hz : z ∈ Icc x y) : f z ≤ riSup f x y :=
  le_csSup (ri_bddAbove hB) (mem_image_of_mem f hz)

theorem le_riInf {f : ℝ → ℝ} {x y c : ℝ} (hxy : x ≤ y) (h : ∀ z ∈ Icc x y, c ≤ f z) :
    c ≤ riInf f x y :=
  le_csInf ((nonempty_Icc.mpr hxy).image f) (by
    rintro _ ⟨z, hz, rfl⟩
    exact h z hz)

theorem riSup_le {f : ℝ → ℝ} {x y c : ℝ} (hxy : x ≤ y) (h : ∀ z ∈ Icc x y, f z ≤ c) :
    riSup f x y ≤ c :=
  csSup_le ((nonempty_Icc.mpr hxy).image f) (by
    rintro _ ⟨z, hz, rfl⟩
    exact h z hz)

theorem riInf_le_riSup {f : ℝ → ℝ} {x y B : ℝ} (hxy : x ≤ y)
    (hB : ∀ w ∈ Icc x y, |f w| ≤ B) : riInf f x y ≤ riSup f x y :=
  (riInf_le hB ⟨le_rfl, hxy⟩).trans (le_riSup hB ⟨le_rfl, hxy⟩)

theorem riSup_bounds {f : ℝ → ℝ} {x y B : ℝ} (hxy : x ≤ y) (hB : ∀ w ∈ Icc x y, |f w| ≤ B) :
    -B ≤ riSup f x y ∧ riSup f x y ≤ B :=
  ⟨(abs_le.mp (hB x ⟨le_rfl, hxy⟩)).1.trans (le_riSup hB ⟨le_rfl, hxy⟩),
    riSup_le hxy fun z hz => (abs_le.mp (hB z hz)).2⟩

theorem riInf_bounds {f : ℝ → ℝ} {x y B : ℝ} (hxy : x ≤ y) (hB : ∀ w ∈ Icc x y, |f w| ≤ B) :
    -B ≤ riInf f x y ∧ riInf f x y ≤ B :=
  ⟨le_riInf hxy fun z hz => (abs_le.mp (hB z hz)).1,
    (riInf_le hB ⟨le_rfl, hxy⟩).trans (abs_le.mp (hB x ⟨le_rfl, hxy⟩)).2⟩

theorem RiIsPartition.piece_bound {f : ℝ → ℝ} {a b B : ℝ} {P : Finset ℝ}
    (hP : RiIsPartition a b P) (hB : ∀ z ∈ Icc a b, |f z| ≤ B) {x : ℝ} (hx : x ∈ P) :
    ∀ z ∈ Icc x (riNext P x), |f z| ≤ B :=
  fun z hz => hB z (hP.piece_subset hx hz)

/-- Cutting a piece lowers the supremum part and raises the infimum part. -/
theorem riSup_split {f : ℝ → ℝ} {u y v B : ℝ} (hB : ∀ z ∈ Icc u v, |f z| ≤ B) (huy : u ≤ y)
    (hyv : y ≤ v) :
    riSup f u y * (y - u) + riSup f y v * (v - y) ≤ riSup f u v * (v - u) := by
  have h1 : riSup f u y ≤ riSup f u v :=
    riSup_le huy fun z hz => le_riSup hB ⟨hz.1, hz.2.trans hyv⟩
  have h2 : riSup f y v ≤ riSup f u v :=
    riSup_le hyv fun z hz => le_riSup hB ⟨huy.trans hz.1, hz.2⟩
  have e : riSup f u v * (v - u) = riSup f u v * (y - u) + riSup f u v * (v - y) := by ring
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr huy))
    (mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hyv))

theorem riInf_split {f : ℝ → ℝ} {u y v B : ℝ} (hB : ∀ z ∈ Icc u v, |f z| ≤ B) (huy : u ≤ y)
    (hyv : y ≤ v) :
    riInf f u v * (v - u) ≤ riInf f u y * (y - u) + riInf f y v * (v - y) := by
  have h1 : riInf f u v ≤ riInf f u y :=
    le_riInf huy fun z hz => riInf_le hB ⟨hz.1, hz.2.trans hyv⟩
  have h2 : riInf f u v ≤ riInf f y v :=
    le_riInf hyv fun z hz => riInf_le hB ⟨huy.trans hz.1, hz.2⟩
  have e : riInf f u v * (v - u) = riInf f u v * (y - u) + riInf f u v * (v - y) := by ring
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr huy))
    (mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hyv))

/-! ### Lower and upper sums -/

/-- Lower sum: the lower sum of `f` for the partition `P` is `L(f, P) = Σₖ mₖ Δxₖ`, where `mₖ`
is the infimum of `f` on the `k`-th piece.

In Lean: the sum runs over the left ends `x ∈ P`, with the piece `[x, riNext P x]`. -/
@[book "def:lower-sum"]
noncomputable def riLowerSum (f : ℝ → ℝ) (P : Finset ℝ) : ℝ :=
  riPieceSum P fun x y => riInf f x y * (y - x)

/-- Upper sum: the upper sum of `f` for the partition `P` is `U(f, P) = Σₖ Mₖ Δxₖ`, where `Mₖ`
is the supremum of `f` on the `k`-th piece.

In Lean: the sum runs over the left ends `x ∈ P`, with the piece `[x, riNext P x]`. -/
@[book "def:upper-sum"]
noncomputable def riUpperSum (f : ℝ → ℝ) (P : Finset ℝ) : ℝ :=
  riPieceSum P fun x y => riSup f x y * (y - x)

/-- The gap `U(f, P) - L(f, P)` is the sum of `(Mₖ - mₖ) Δxₖ`. -/
theorem riUpperSum_sub_riLowerSum (f : ℝ → ℝ) (P : Finset ℝ) :
    riUpperSum f P - riLowerSum f P =
      riPieceSum P fun x y => (riSup f x y - riInf f x y) * (y - x) := by
  simp only [riUpperSum, riLowerSum, riPieceSum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The lower sum is at most the upper sum, and both lie in `[m (b - a), M (b - a)]` when
`m ≤ f ≤ M` on `[a, b]`. -/
theorem ri_sum_bounds {f : ℝ → ℝ} {a b B : ℝ} (hB : ∀ z ∈ Icc a b, |f z| ≤ B) {P : Finset ℝ}
    (hP : RiIsPartition a b P) {m M : ℝ} (hm : ∀ z ∈ Icc a b, m ≤ f z)
    (hM : ∀ z ∈ Icc a b, f z ≤ M) :
    m * (b - a) ≤ riLowerSum f P ∧ riLowerSum f P ≤ riUpperSum f P ∧
      riUpperSum f P ≤ M * (b - a) := by
  have hw := riPieceSum_width hP
  simp only [riPieceSum] at hw
  refine ⟨?_, ?_, ?_⟩
  · rw [← hw, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_
      (sub_nonneg.mpr (le_riNext P x))
    exact le_riInf (le_riNext P x) fun z hz => hm z (hP.piece_subset hx hz)
  · refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_
      (sub_nonneg.mpr (le_riNext P x))
    exact riInf_le_riSup (le_riNext P x) (hP.piece_bound hB hx)
  · rw [← hw, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_
      (sub_nonneg.mpr (le_riNext P x))
    exact riSup_le (le_riNext P x) fun z hz => hM z (hP.piece_subset hx hz)

theorem riLowerSum_le_riUpperSum {f : ℝ → ℝ} {a b : ℝ} (hf : RiBounded f a b) {P : Finset ℝ}
    (hP : RiIsPartition a b P) : riLowerSum f P ≤ riUpperSum f P := by
  obtain ⟨B, hB⟩ := hf
  exact (ri_sum_bounds hB hP (m := -B) (M := B) (fun z hz => (abs_le.mp (hB z hz)).1)
    (fun z hz => (abs_le.mp (hB z hz)).2)).2.1

/-! ### Refinements -/

/-- Refinement: a partition `P'` of `[a, b]` is a refinement of the partition `P` when
`P ⊆ P'`: each point of `P` is a point of `P'`. -/
@[book "def:refinement"]
def RiRefines (P P' : Finset ℝ) : Prop :=
  P ⊆ P'

/-- For any two partitions `P` and `Q`, the union `P ∪ Q` is a partition and a refinement of
both, the common refinement. -/
theorem ri_common_refinement {a b : ℝ} {P Q : Finset ℝ} (hP : RiIsPartition a b P)
    (hQ : RiIsPartition a b Q) :
    RiIsPartition a b (P ∪ Q) ∧ RiRefines P (P ∪ Q) ∧ RiRefines Q (P ∪ Q) :=
  ⟨hP.union hQ, Finset.subset_union_left, Finset.subset_union_right⟩

/-- Refinement moves the sums together: if `P'` is a refinement of `P`, then
`L(f, P) ≤ L(f, P') ≤ U(f, P') ≤ U(f, P)`.

In Lean: `f` is bounded on `[a, b]`, as everywhere in the chapter. -/
@[book "lem:ri-refinement"]
theorem ri_refinement {f : ℝ → ℝ} {a b : ℝ} (hf : RiBounded f a b) {P P' : Finset ℝ}
    (hP : RiIsPartition a b P) (hP' : RiIsPartition a b P') (hPP' : RiRefines P P') :
    riLowerSum f P ≤ riLowerSum f P' ∧ riLowerSum f P' ≤ riUpperSum f P' ∧
      riUpperSum f P' ≤ riUpperSum f P := by
  obtain ⟨B, hB⟩ := hf
  have key : riLowerSum f P ≤ riLowerSum f P' ∧ riUpperSum f P' ≤ riUpperSum f P := by
    refine ri_insert_induction hP
      (fun R => riLowerSum f P ≤ riLowerSum f R ∧ riUpperSum f R ≤ riUpperSum f P)
      ⟨le_rfl, le_rfl⟩ ?_ hP' hPP'
    intro R y hR _ hy hyR ih
    obtain ⟨u, hu, huy, hyv, hv, -, hsum⟩ := riPieceSum_insert hR hy hyR
    have hB' : ∀ z ∈ Icc u (riNext R u), |f z| ≤ B := hR.piece_bound hB hu
    have h1 := riInf_split hB' huy.le hyv.le
    have h2 := riSup_split hB' huy.le hyv.le
    simp only [riLowerSum, riUpperSum, hsum] at ih ⊢
    constructor <;> linarith [ih.1, ih.2]
  exact ⟨key.1, riLowerSum_le_riUpperSum ⟨B, hB⟩ hP', key.2⟩

/-- Each lower sum is below each upper sum: for any two partitions `P` and `Q` of `[a, b]`,
`L(f, P) ≤ U(f, Q)`. -/
@[book "lem:ri-lower-upper"]
theorem ri_lower_le_upper {f : ℝ → ℝ} {a b : ℝ} (hf : RiBounded f a b) {P Q : Finset ℝ}
    (hP : RiIsPartition a b P) (hQ : RiIsPartition a b Q) :
    riLowerSum f P ≤ riUpperSum f Q := by
  obtain ⟨hR, hPR, hQR⟩ := ri_common_refinement hP hQ
  have h1 := ri_refinement hf hP hR hPR
  have h2 := ri_refinement hf hQ hR hQR
  linarith [h1.1, h1.2.1, h2.2.2]

/-! ### Lower and upper integrals -/

/-- Lower and upper integral: for `f` bounded on `[a, b]`, the lower integral is
`L(f) = sup {L(f, P) : P a partition of [a, b]}`. -/
@[book "def:ri-lower-upper-integral"]
noncomputable def riLowerIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup (riLowerSum f '' {P | RiIsPartition a b P})

/-- Lower and upper integral: for `f` bounded on `[a, b]`, the upper integral is
`U(f) = inf {U(f, P) : P a partition of [a, b]}`. -/
@[book "def:ri-lower-upper-integral"]
noncomputable def riUpperIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sInf (riUpperSum f '' {P | RiIsPartition a b P})

theorem ri_partitions_nonempty {a b : ℝ} (hab : a ≤ b) (g : Finset ℝ → ℝ) :
    (g '' {P | RiIsPartition a b P}).Nonempty :=
  ⟨_, mem_image_of_mem g (show {a, b} ∈ {P | RiIsPartition a b P} from riIsPartition_pair hab)⟩

theorem riLowerSum_le_riLowerIntegral {f : ℝ → ℝ} {a b : ℝ} (hf : RiBounded f a b)
    {P : Finset ℝ} (hP : RiIsPartition a b P) : riLowerSum f P ≤ riLowerIntegral f a b := by
  refine le_csSup ⟨riUpperSum f P, ?_⟩ (mem_image_of_mem _ hP)
  rintro _ ⟨Q, hQ, rfl⟩
  exact ri_lower_le_upper hf hQ hP

theorem riUpperIntegral_le_riUpperSum {f : ℝ → ℝ} {a b : ℝ} (hf : RiBounded f a b)
    {P : Finset ℝ} (hP : RiIsPartition a b P) : riUpperIntegral f a b ≤ riUpperSum f P := by
  refine csInf_le ⟨riLowerSum f P, ?_⟩ (mem_image_of_mem _ hP)
  rintro _ ⟨Q, hQ, rfl⟩
  exact ri_lower_le_upper hf hP hQ

theorem riLowerIntegral_le {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ P, RiIsPartition a b P → riLowerSum f P ≤ c) : riLowerIntegral f a b ≤ c := by
  refine csSup_le (ri_partitions_nonempty hab _) ?_
  rintro _ ⟨P, hP, rfl⟩
  exact h P hP

theorem le_riUpperIntegral {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (h : ∀ P, RiIsPartition a b P → c ≤ riUpperSum f P) : c ≤ riUpperIntegral f a b := by
  refine le_csInf (ri_partitions_nonempty hab _) ?_
  rintro _ ⟨P, hP, rfl⟩
  exact h P hP

/-- The lower integral is at most the upper integral: for each bounded function `f` on
`[a, b]`, and for each partition `P`, `L(f, P) ≤ L(f) ≤ U(f) ≤ U(f, P)`. -/
@[book "prop:ri-lower-le-upper"]
theorem ri_lower_le_upper_integral {f : ℝ → ℝ} {a b : ℝ} (hf : RiBounded f a b)
    {P : Finset ℝ} (hP : RiIsPartition a b P) :
    riLowerSum f P ≤ riLowerIntegral f a b ∧ riLowerIntegral f a b ≤ riUpperIntegral f a b ∧
      riUpperIntegral f a b ≤ riUpperSum f P :=
  ⟨riLowerSum_le_riLowerIntegral hf hP,
    le_riUpperIntegral hP.le fun _ hQ =>
      riLowerIntegral_le hP.le fun _ hR => ri_lower_le_upper hf hR hQ,
    riUpperIntegral_le_riUpperSum hf hP⟩

theorem riLowerIntegral_le_riUpperIntegral {f : ℝ → ℝ} {a b : ℝ} (hf : RiBounded f a b)
    (hab : a ≤ b) : riLowerIntegral f a b ≤ riUpperIntegral f a b :=
  (ri_lower_le_upper_integral hf (riIsPartition_pair hab)).2.1

/-! ### The integral -/

/-- Riemann integrable: a bounded function `f` on `[a, b]` is Riemann integrable on `[a, b]`
when `L(f) = U(f)`. -/
@[book "def:riemann-integrable"]
def RiIntegrable (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  RiBounded f a b ∧ riLowerIntegral f a b = riUpperIntegral f a b

/-- Riemann integral: if `f` is integrable on `[a, b]`, the common value `L(f) = U(f)` is the
Riemann integral of `f` over `[a, b]`, written `∫_a^b f` or `∫_a^b f(x) dx`.

In Lean: `riIntegral f a b` is the lower integral, defined for each `f`. For an integrable `f`
it is the common value of the book. -/
@[book "def:riemann-integral"]
noncomputable def riIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  riLowerIntegral f a b

theorem RiIntegrable.integral_eq_upper {f : ℝ → ℝ} {a b : ℝ} (hf : RiIntegrable f a b) :
    riIntegral f a b = riUpperIntegral f a b :=
  hf.2

/-- The integral lies between each lower sum and each upper sum. -/
theorem RiIntegrable.sum_bounds {f : ℝ → ℝ} {a b : ℝ} (hf : RiIntegrable f a b)
    {P : Finset ℝ} (hP : RiIsPartition a b P) :
    riLowerSum f P ≤ riIntegral f a b ∧ riIntegral f a b ≤ riUpperSum f P :=
  ⟨riLowerSum_le_riLowerIntegral hf.1 hP,
    hf.integral_eq_upper ▸ riUpperIntegral_le_riUpperSum hf.1 hP⟩

/-- The constant function `c` has the integral `c (b - a)`. -/
theorem ri_integral_const {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    RiIntegrable (fun _ => c) a b ∧ riIntegral (fun _ => c) a b = c * (b - a) := by
  have hB : ∀ z ∈ Icc a b, |(fun _ => c) z| ≤ |c| := fun _ _ => le_rfl
  have hs : ∀ P, RiIsPartition a b P →
      riLowerSum (fun _ => c) P = c * (b - a) ∧ riUpperSum (fun _ => c) P = c * (b - a) :=
    fun P hP => by
      have h := ri_sum_bounds hB hP (m := c) (M := c) (fun _ _ => le_rfl) fun _ _ => le_rfl
      constructor <;> linarith [h.1, h.2.1, h.2.2]
  have hL : riLowerIntegral (fun _ => c) a b = c * (b - a) :=
    le_antisymm (riLowerIntegral_le hab fun P hP => (hs P hP).1.le)
      ((hs _ (riIsPartition_pair hab)).1 ▸
        riLowerSum_le_riLowerIntegral ⟨_, hB⟩ (riIsPartition_pair hab))
  have hU : riUpperIntegral (fun _ => c) a b = c * (b - a) :=
    le_antisymm ((hs _ (riIsPartition_pair hab)).2 ▸
        riUpperIntegral_le_riUpperSum ⟨_, hB⟩ (riIsPartition_pair hab))
      (le_riUpperIntegral hab fun P hP => (hs P hP).2.ge)
  exact ⟨⟨⟨_, hB⟩, hL.trans hU.symm⟩, hL⟩

/-- Riemann's criterion: a bounded function `f` on `[a, b]` is integrable if and only if for
each `ε > 0` there is a partition `P` of `[a, b]` with `U(f, P) - L(f, P) < ε`.

In Lean: `a ≤ b`, so that `[a, b]` has partitions. -/
@[book "thm:riemann-criterion"]
theorem ri_riemann_criterion {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : RiBounded f a b) :
    RiIntegrable f a b ↔
      ∀ ε > 0, ∃ P, RiIsPartition a b P ∧ riUpperSum f P - riLowerSum f P < ε := by
  constructor
  · intro hI ε hε
    obtain ⟨_, ⟨P₁, hP₁, rfl⟩, h₁⟩ := exists_lt_of_lt_csSup (ri_partitions_nonempty hab _)
      (sub_lt_self (riLowerIntegral f a b) (half_pos hε))
    obtain ⟨_, ⟨P₂, hP₂, rfl⟩, h₂⟩ := exists_lt_of_csInf_lt (ri_partitions_nonempty hab _)
      (lt_add_of_pos_right (riUpperIntegral f a b) (half_pos hε))
    obtain ⟨hP, hP₁P, hP₂P⟩ := ri_common_refinement hP₁ hP₂
    have r1 := ri_refinement hf hP₁ hP hP₁P
    have r2 := ri_refinement hf hP₂ hP hP₂P
    exact ⟨_, hP, by linarith [hI.2, r1.1, r2.2.2]⟩
  · intro h
    refine ⟨hf, le_antisymm (riLowerIntegral_le_riUpperIntegral hf hab) ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨P, hP, hgap⟩ := h _ (sub_pos.mpr hlt)
    have := ri_lower_le_upper_integral hf hP
    linarith [this.1, this.2.2]

/-- A number that is squeezed by good partitions is the integral: if for each `ε > 0` some
partition `P` has `I - ε < L(f, P)` and `U(f, P) < I + ε`, then `f` is integrable with the
integral `I`. -/
theorem ri_integrable_of_squeeze {f : ℝ → ℝ} {a b I : ℝ} (hab : a ≤ b) (hf : RiBounded f a b)
    (h : ∀ ε > 0, ∃ P, RiIsPartition a b P ∧ I - ε < riLowerSum f P ∧ riUpperSum f P < I + ε) :
    RiIntegrable f a b ∧ riIntegral f a b = I := by
  have hI : RiIntegrable f a b := by
    refine (ri_riemann_criterion hab hf).mpr fun ε hε => ?_
    obtain ⟨P, hP, h1, h2⟩ := h (ε / 2) (half_pos hε)
    exact ⟨P, hP, by linarith⟩
  refine ⟨hI, ?_⟩
  by_contra hne
  obtain ⟨P, hP, h1, h2⟩ := h |riIntegral f a b - I| (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hb := hI.sum_bounds hP
  rcases le_total 0 (riIntegral f a b - I) with h0 | h0
  · rw [abs_of_nonneg h0] at h2
    linarith [hb.2]
  · rw [abs_of_nonpos h0] at h1
    linarith [hb.1]

/-- Integrals as limits of sums: let `f` be bounded on `[a, b]`, and let `(Pₙ)` be a sequence of
partitions with `U(f, Pₙ) - L(f, Pₙ) → 0`. Then `f` is integrable, and
`∫_a^b f = lim L(f, Pₙ) = lim U(f, Pₙ)`.

In Lean: `a ≤ b`, and the limits are Mathlib's `Filter.Tendsto`. -/
@[book "cor:ri-sequence-of-partitions"]
theorem ri_sequence_of_partitions {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : RiBounded f a b)
    (P : ℕ → Finset ℝ) (hP : ∀ n, RiIsPartition a b (P n))
    (hgap : Tendsto (fun n => riUpperSum f (P n) - riLowerSum f (P n)) atTop (𝓝 0)) :
    RiIntegrable f a b ∧ Tendsto (fun n => riLowerSum f (P n)) atTop (𝓝 (riIntegral f a b)) ∧
      Tendsto (fun n => riUpperSum f (P n)) atTop (𝓝 (riIntegral f a b)) := by
  have hI : RiIntegrable f a b := by
    refine (ri_riemann_criterion hab hf).mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hgap) ε hε
    have := hN N le_rfl
    rw [Real.dist_eq, sub_zero] at this
    exact ⟨P N, hP N, (le_abs_self _).trans_lt this⟩
  refine ⟨hI, ?_, ?_⟩
  · have h1 : Tendsto (fun n => riIntegral f a b - (riUpperSum f (P n) - riLowerSum f (P n)))
        atTop (𝓝 (riIntegral f a b)) := by
      simpa using tendsto_const_nhds.sub hgap
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_)
      fun n => (hI.sum_bounds (hP n)).1
    have := hI.sum_bounds (hP n)
    simp only
    linarith [this.2]
  · have h1 : Tendsto (fun n => riIntegral f a b + (riUpperSum f (P n) - riLowerSum f (P n)))
        atTop (𝓝 (riIntegral f a b)) := by
      simpa using tendsto_const_nhds.add hgap
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun n => (hI.sum_bounds (hP n)).2) fun n => ?_
    have := hI.sum_bounds (hP n)
    simp only
    linarith [this.1]

/-! ### Fine partitions -/

/-- The partition of `[a, b]` into `n` equal pieces, with the points `xₖ = a + k (b - a) / n`
for `k = 0, …, n`. -/
noncomputable def riEqualPartition (a b : ℝ) (n : ℕ) : Finset ℝ :=
  (Finset.range (n + 1)).image fun k : ℕ => a + k * ((b - a) / n)

theorem mem_riEqualPartition {a b x : ℝ} {n : ℕ} :
    x ∈ riEqualPartition a b n ↔ ∃ k : ℕ, k ≤ n ∧ a + k * ((b - a) / n) = x := by
  simp [riEqualPartition]

theorem riEqualPartition_isPartition {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 0 < n) :
    RiIsPartition a b (riEqualPartition a b n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hh : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.mpr hab) hn'.le
  refine ⟨mem_riEqualPartition.mpr ⟨0, Nat.zero_le _, by simp⟩,
    mem_riEqualPartition.mpr ⟨n, le_rfl, by field_simp; ring⟩, fun x hx => ?_⟩
  obtain ⟨k, hk, rfl⟩ := mem_riEqualPartition.mp hx
  have hk' : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hh), ?_⟩
  calc a + k * ((b - a) / n) ≤ a + n * ((b - a) / n) := by gcongr
    _ = b := by field_simp; ring

theorem riEqualPartition_next {a b : ℝ} (hab : a < b) {n k : ℕ} (hk : k < n) :
    riNext (riEqualPartition a b n) (a + k * ((b - a) / n)) =
      a + (k + 1 : ℝ) * ((b - a) / n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (k.zero_le.trans_lt hk)
  have hh : 0 < (b - a) / n := div_pos (sub_pos.mpr hab) hn'
  apply riNext_eq
  · exact mem_riEqualPartition.mpr ⟨k + 1, hk, by push_cast; ring⟩
  · nlinarith
  · intro z hz hlt
    obtain ⟨j, -, rfl⟩ := mem_riEqualPartition.mp hz
    have hkj : k < j := by
      by_contra hjk
      push Not at hjk
      have : (j : ℝ) ≤ k := Nat.cast_le.mpr hjk
      nlinarith
    have : (k : ℝ) + 1 ≤ j := by exact_mod_cast hkj
    nlinarith

theorem riEqualPartition_width {a b : ℝ} (hab : a < b) {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : x ∈ riEqualPartition a b n) : riNext (riEqualPartition a b n) x - x ≤ (b - a) / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hh : 0 < (b - a) / n := div_pos (sub_pos.mpr hab) hn'
  obtain ⟨k, hk, rfl⟩ := mem_riEqualPartition.mp hx
  rcases hk.lt_or_eq with hk | hk
  · rw [riEqualPartition_next hab hk]
    linarith
  · subst hk
    rw [riNext_of_forall_le fun z hz => ?_]
    · linarith
    · obtain ⟨j, hj, rfl⟩ := mem_riEqualPartition.mp hz
      have : (j : ℝ) ≤ k := Nat.cast_le.mpr hj
      nlinarith

/-- For each `δ > 0` there is a partition of `[a, b]` whose pieces are all shorter than `δ`. -/
theorem ri_exists_fine {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ P, RiIsPartition a b P ∧ ∀ x ∈ P, riNext P x - x < δ := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (sub_pos.mpr hab).le hδ.le) hn
    exact_mod_cast this
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hlt : (b - a) / n < δ := by
    rw [div_lt_iff₀ hn']
    rw [div_lt_iff₀ hδ] at hn
    linarith
  exact ⟨_, riEqualPartition_isPartition hab.le hn0,
    fun x hx => (riEqualPartition_width hab hn0 hx).trans_lt hlt⟩

/-- If each piece of `P` has an oscillation `Mₖ - mₖ` of at most `η`, then
`U(f, P) - L(f, P) ≤ η (b - a)`. -/
theorem ri_gap_le {f : ℝ → ℝ} {a b η : ℝ} {P : Finset ℝ} (hP : RiIsPartition a b P)
    (h : ∀ x ∈ P, riSup f x (riNext P x) - riInf f x (riNext P x) ≤ η) :
    riUpperSum f P - riLowerSum f P ≤ η * (b - a) := by
  have hw := riPieceSum_width hP
  rw [riUpperSum_sub_riLowerSum, ← hw]
  simp only [riPieceSum, Finset.mul_sum]
  exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (h x hx)
    (sub_nonneg.mpr (le_riNext P x))

/-! ### Monotone and continuous functions -/

theorem ri_monotone_integrable_aux {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : MonotoneOn f (Icc a b)) : RiIntegrable f a b := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hbd : RiBounded f a b := ⟨max |f a| |f b|, fun x hx => abs_le.mpr
    ⟨by linarith [neg_abs_le (f a), le_max_left |f a| |f b|, hf ha hx hx.1],
      by linarith [le_abs_self (f b), le_max_right |f a| |f b|, hf hx hb hx.2]⟩⟩
  refine (ri_riemann_criterion hab.le hbd).mpr fun ε hε => ?_
  have hfab : f a ≤ f b := hf ha hb hab.le
  set h := ε / (f b - f a + 1) with hh
  have hpos : 0 < h := div_pos hε (by linarith)
  obtain ⟨P, hP, hfine⟩ := ri_exists_fine hab hpos
  refine ⟨P, hP, ?_⟩
  have hsup : ∀ x ∈ P, riSup f x (riNext P x) - riInf f x (riNext P x) ≤
      f (riNext P x) - f x := by
    intro x hx
    have hsub := hP.piece_subset hx
    have hxn := le_riNext P x
    have h1 : riSup f x (riNext P x) ≤ f (riNext P x) :=
      riSup_le hxn fun z hz => hf (hsub hz) (hsub ⟨hxn, le_rfl⟩) hz.2
    have h2 : f x ≤ riInf f x (riNext P x) :=
      le_riInf hxn fun z hz => hf (hsub ⟨le_rfl, hxn⟩) (hsub hz) hz.1
    linarith
  have htel : riPieceSum P (fun x y => f y - f x) = f b - f a :=
    riPieceSum_telescope hP (fun x => sub_self (f x)) fun u y v _ _ _ _ => by ring
  have hgap : riUpperSum f P - riLowerSum f P ≤ h * (f b - f a) := by
    rw [riUpperSum_sub_riLowerSum, ← htel]
    simp only [riPieceSum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hxn := le_riNext P x
    have hmono : f x ≤ f (riNext P x) :=
      hf (hP.2.2 x hx) (hP.next_mem hx) hxn
    calc (riSup f x (riNext P x) - riInf f x (riNext P x)) * (riNext P x - x)
        ≤ (f (riNext P x) - f x) * (riNext P x - x) :=
          mul_le_mul_of_nonneg_right (hsup x hx) (sub_nonneg.mpr hxn)
      _ ≤ (f (riNext P x) - f x) * h :=
          mul_le_mul_of_nonneg_left (hfine x hx).le (sub_nonneg.mpr hmono)
      _ = h * (f (riNext P x) - f x) := by ring
  have : h * (f b - f a) < ε := by
    rw [hh, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-! ### Rules for sums and integrals -/

theorem ri_sSup_image_mul {α : Type*} {c : ℝ} (hc : 0 ≤ c) (g : α → ℝ) (S : Set α) :
    sSup ((fun s => c * g s) '' S) = c * sSup (g '' S) := by
  have h := Real.sSup_smul_of_nonneg hc (g '' S)
  rw [← Set.image_smul, Set.image_image] at h
  simpa only [smul_eq_mul] using h

theorem ri_sInf_image_mul {α : Type*} {c : ℝ} (hc : 0 ≤ c) (g : α → ℝ) (S : Set α) :
    sInf ((fun s => c * g s) '' S) = c * sInf (g '' S) := by
  have h := Real.sInf_smul_of_nonneg hc (g '' S)
  rw [← Set.image_smul, Set.image_image] at h
  simpa only [smul_eq_mul] using h

theorem ri_image_neg {α : Type*} (g : α → ℝ) (S : Set α) :
    (fun s => -g s) '' S = -(g '' S) := by
  ext z
  simp only [mem_image, Set.mem_neg]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, (neg_neg _).symm⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨s, hs, by rw [h, neg_neg]⟩

theorem ri_sSup_image_neg {α : Type*} (g : α → ℝ) (S : Set α) :
    sSup ((fun s => -g s) '' S) = -sInf (g '' S) := by
  rw [ri_image_neg, Real.sSup_neg]

theorem ri_sInf_image_neg {α : Type*} (g : α → ℝ) (S : Set α) :
    sInf ((fun s => -g s) '' S) = -sSup (g '' S) := by
  rw [ri_image_neg, Real.sInf_neg]

theorem riBounded_mul {f : ℝ → ℝ} {a b : ℝ} (hf : RiBounded f a b) (c : ℝ) :
    RiBounded (fun x => c * f x) a b := by
  obtain ⟨B, hB⟩ := hf
  refine ⟨|c| * B, fun x hx => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hB x hx) (abs_nonneg c)

theorem riBounded_neg {f : ℝ → ℝ} {a b : ℝ} (hf : RiBounded f a b) :
    RiBounded (fun x => -f x) a b := by
  obtain ⟨B, hB⟩ := hf
  exact ⟨B, fun x hx => by rw [abs_neg]; exact hB x hx⟩

theorem riBounded_add {f g : ℝ → ℝ} {a b : ℝ} (hf : RiBounded f a b) (hg : RiBounded g a b) :
    RiBounded (fun x => f x + g x) a b := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨C, hC⟩ := hg
  exact ⟨B + C, fun x hx => (abs_add_le _ _).trans (add_le_add (hB x hx) (hC x hx))⟩

/-- Scaling by `c ≥ 0` scales the lower and the upper integral. -/
theorem ri_integrals_mul {f : ℝ → ℝ} {a b c : ℝ} (hc : 0 ≤ c) :
    riLowerIntegral (fun x => c * f x) a b = c * riLowerIntegral f a b ∧
      riUpperIntegral (fun x => c * f x) a b = c * riUpperIntegral f a b := by
  have hL : ∀ P, riLowerSum (fun x => c * f x) P = c * riLowerSum f P := fun P => by
    simp only [riLowerSum, riPieceSum, riInf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ri_sInf_image_mul hc f]
    ring
  have hU : ∀ P, riUpperSum (fun x => c * f x) P = c * riUpperSum f P := fun P => by
    simp only [riUpperSum, riPieceSum, riSup, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ri_sSup_image_mul hc f]
    ring
  constructor
  · rw [riLowerIntegral, riLowerIntegral, ← ri_sSup_image_mul hc]
    simp only [hL]
  · rw [riUpperIntegral, riUpperIntegral, ← ri_sInf_image_mul hc]
    simp only [hU]

/-- Negation exchanges the lower and the upper integral, with a sign. -/
theorem ri_integrals_neg (f : ℝ → ℝ) (a b : ℝ) :
    riLowerIntegral (fun x => -f x) a b = -riUpperIntegral f a b ∧
      riUpperIntegral (fun x => -f x) a b = -riLowerIntegral f a b := by
  have hinf : ∀ x y, riInf (fun z => -f z) x y = -riSup f x y := fun x y => by
    simp only [riInf, riSup]
    exact ri_sInf_image_neg f _
  have hsup : ∀ x y, riSup (fun z => -f z) x y = -riInf f x y := fun x y => by
    simp only [riInf, riSup]
    exact ri_sSup_image_neg f _
  have hL : ∀ P, riLowerSum (fun x => -f x) P = -riUpperSum f P := fun P => by
    simp only [riLowerSum, riUpperSum, riPieceSum, hinf, neg_mul, Finset.sum_neg_distrib]
  have hU : ∀ P, riUpperSum (fun x => -f x) P = -riLowerSum f P := fun P => by
    simp only [riLowerSum, riUpperSum, riPieceSum, hsup, neg_mul, Finset.sum_neg_distrib]
  constructor
  · rw [riLowerIntegral, riUpperIntegral, ← ri_sSup_image_neg]
    simp only [hL]
  · rw [riLowerIntegral, riUpperIntegral, ← ri_sInf_image_neg]
    simp only [hU]

theorem RiIntegrable.neg {f : ℝ → ℝ} {a b : ℝ} (hf : RiIntegrable f a b) :
    RiIntegrable (fun x => -f x) a b ∧ riIntegral (fun x => -f x) a b = -riIntegral f a b := by
  obtain ⟨h1, h2⟩ := ri_integrals_neg f a b
  refine ⟨⟨riBounded_neg hf.1, by rw [h1, h2, hf.2]⟩, ?_⟩
  rw [riIntegral, h1, ← hf.2, riIntegral]

theorem RiIntegrable.const_mul {f : ℝ → ℝ} {a b : ℝ} (hf : RiIntegrable f a b) (c : ℝ) :
    RiIntegrable (fun x => c * f x) a b ∧
      riIntegral (fun x => c * f x) a b = c * riIntegral f a b := by
  have pos : ∀ d, 0 ≤ d → RiIntegrable (fun x => d * f x) a b ∧
      riIntegral (fun x => d * f x) a b = d * riIntegral f a b := fun d hd => by
    obtain ⟨h1, h2⟩ := ri_integrals_mul (f := f) (a := a) (b := b) hd
    exact ⟨⟨riBounded_mul hf.1 d, by rw [h1, h2, hf.2]⟩, h1⟩
  rcases le_total 0 c with hc | hc
  · exact pos c hc
  · obtain ⟨h1, h2⟩ := pos (-c) (neg_nonneg.mpr hc)
    obtain ⟨h3, h4⟩ := h1.neg
    have e : (fun x => -(-c * f x)) = fun x => c * f x := by
      funext x
      ring
    rw [e] at h3 h4
    exact ⟨h3, by rw [h4, h2]; ring⟩

theorem ri_monotone_or_antitone {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b)) : RiIntegrable f a b := by
  rcases hf with hf | hf
  · exact ri_monotone_integrable_aux hab hf
  · have h := (ri_monotone_integrable_aux hab hf.neg).neg.1
    simpa only [neg_neg] using h

/-- Monotone functions are integrable: each monotone function on `[a, b]` is integrable on
`[a, b]`.

In Lean: a monotone function is increasing (`MonotoneOn`) or decreasing (`AntitoneOn`) on
`[a, b]`, and `a < b` as in the chapter. -/
@[book "thm:monotone-integrable"]
theorem ri_monotone_integrable {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b)) : RiIntegrable f a b :=
  ri_monotone_or_antitone hab hf

/-! ### The gap on a piece -/

theorem ri_abs_sub_le_osc {f : ℝ → ℝ} {J : Set ℝ} {B : ℝ} (hB : ∀ z ∈ J, |f z| ≤ B) {s t : ℝ}
    (hs : s ∈ J) (ht : t ∈ J) : |f s - f t| ≤ sSup (f '' J) - sInf (f '' J) := by
  have h1 := le_csSup (ri_bddAbove hB) (mem_image_of_mem f hs)
  have h2 := csInf_le (ri_bddBelow hB) (mem_image_of_mem f ht)
  have h3 := le_csSup (ri_bddAbove hB) (mem_image_of_mem f ht)
  have h4 := csInf_le (ri_bddBelow hB) (mem_image_of_mem f hs)
  rw [abs_le]
  constructor <;> linarith

theorem ri_osc_le {f : ℝ → ℝ} {J : Set ℝ} (hJ : J.Nonempty) {η : ℝ}
    (h : ∀ s ∈ J, ∀ t ∈ J, |f s - f t| ≤ η) : sSup (f '' J) - sInf (f '' J) ≤ η := by
  have hle : sSup (f '' J) ≤ sInf (f '' J) + η := by
    refine csSup_le (hJ.image f) ?_
    rintro _ ⟨s, hs, rfl⟩
    have : f s - η ≤ sInf (f '' J) := by
      refine le_csInf (hJ.image f) ?_
      rintro _ ⟨t, ht, rfl⟩
      linarith [(abs_le.mp (h s hs t ht)).2]
    linarith
  linarith

/-- The gap on a piece: let `f` be bounded on an interval `J`, with supremum `M` and infimum `m`
on `J`. Then `M - m = sup {|f(x) - f(y)| : x, y ∈ J}`.

In Lean: `J` is any nonempty set of reals on which `f` is bounded. -/
@[book "lem:ri-oscillation"]
theorem ri_oscillation {f : ℝ → ℝ} {J : Set ℝ} (hJ : J.Nonempty) {B : ℝ}
    (hB : ∀ z ∈ J, |f z| ≤ B) :
    sSup (f '' J) - sInf (f '' J) = sSup {d | ∃ x ∈ J, ∃ y ∈ J, d = |f x - f y|} := by
  obtain ⟨x₀, hx₀⟩ := hJ
  have hne : {d | ∃ x ∈ J, ∃ y ∈ J, d = |f x - f y|}.Nonempty := ⟨_, x₀, hx₀, x₀, hx₀, rfl⟩
  have hbdd : BddAbove {d | ∃ x ∈ J, ∃ y ∈ J, d = |f x - f y|} := by
    refine ⟨sSup (f '' J) - sInf (f '' J), ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ri_abs_sub_le_osc hB hx hy
  apply le_antisymm
  · exact ri_osc_le ⟨x₀, hx₀⟩ fun s hs t ht => le_csSup hbdd ⟨s, hs, t, ht, rfl⟩
  · refine csSup_le hne ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ri_abs_sub_le_osc hB hx hy

/-- Continuous functions are integrable: each continuous function on `[a, b]` is integrable on
`[a, b]`.

In Lean: `a < b` as in the chapter. -/
@[book "thm:continuous-integrable"]
theorem ri_continuous_integrable {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) : RiIntegrable f a b := by
  obtain ⟨B, hB⟩ := ivl_bounded hf
  refine (ri_riemann_criterion hab.le ⟨B, hB⟩).mpr fun ε hε => ?_
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨δ, hδ, hu⟩ := ivl_heine_cantor hf (ε / (2 * (b - a))) (by positivity)
  obtain ⟨P, hP, hfine⟩ := ri_exists_fine hab hδ
  refine ⟨P, hP, ?_⟩
  have hgap := ri_gap_le (f := f) (η := ε / (2 * (b - a))) hP fun x hx => by
    have hsub := hP.piece_subset hx
    refine ri_osc_le (J := Icc x (riNext P x)) ⟨x, le_rfl, le_riNext P x⟩ fun s hs t ht =>
      (hu s (hsub hs) t (hsub ht) ?_).le
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, hfine x hx]
  have : ε / (2 * (b - a)) * (b - a) = ε / 2 := by field_simp
  linarith

/-! ### Properties of the integral -/

theorem ri_add_sums {f g : ℝ → ℝ} {a b : ℝ} (hf : RiBounded f a b) (hg : RiBounded g a b)
    {P : Finset ℝ} (hP : RiIsPartition a b P) :
    riLowerSum f P + riLowerSum g P ≤ riLowerSum (fun x => f x + g x) P ∧
      riUpperSum (fun x => f x + g x) P ≤ riUpperSum f P + riUpperSum g P := by
  obtain ⟨B, hB⟩ := hf
  obtain ⟨C, hC⟩ := hg
  constructor
  · simp only [riLowerSum, riPieceSum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    have hxn := le_riNext P x
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right (le_riInf hxn fun z hz => ?_) (sub_nonneg.mpr hxn)
    exact add_le_add (riInf_le (hP.piece_bound hB hx) hz) (riInf_le (hP.piece_bound hC hx) hz)
  · simp only [riUpperSum, riPieceSum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x hx => ?_
    have hxn := le_riNext P x
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right (riSup_le hxn fun z hz => ?_) (sub_nonneg.mpr hxn)
    exact add_le_add (le_riSup (hP.piece_bound hB hx) hz) (le_riSup (hP.piece_bound hC hx) hz)

theorem RiIntegrable.add {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : RiIntegrable f a b)
    (hg : RiIntegrable g a b) :
    RiIntegrable (fun x => f x + g x) a b ∧
      riIntegral (fun x => f x + g x) a b = riIntegral f a b + riIntegral g a b := by
  have hfg := riBounded_add hf.1 hg.1
  have hL : riLowerIntegral f a b + riLowerIntegral g a b ≤
      riLowerIntegral (fun x => f x + g x) a b := by
    have h1 : ∀ P₂, RiIsPartition a b P₂ →
        riLowerIntegral f a b ≤ riLowerIntegral (fun x => f x + g x) a b - riLowerSum g P₂ :=
      fun P₂ hP₂ => riLowerIntegral_le hab fun P₁ hP₁ => by
        obtain ⟨hR, h1R, h2R⟩ := ri_common_refinement hP₁ hP₂
        have r1 := ri_refinement hf.1 hP₁ hR h1R
        have r2 := ri_refinement hg.1 hP₂ hR h2R
        have s := ri_add_sums hf.1 hg.1 hR
        have := riLowerSum_le_riLowerIntegral hfg hR
        linarith [r1.1, r2.1, s.1]
    have h2 : riLowerIntegral g a b ≤
        riLowerIntegral (fun x => f x + g x) a b - riLowerIntegral f a b :=
      riLowerIntegral_le hab fun P₂ hP₂ => by linarith [h1 P₂ hP₂]
    linarith
  have hU : riUpperIntegral (fun x => f x + g x) a b ≤
      riUpperIntegral f a b + riUpperIntegral g a b := by
    have h1 : ∀ P₂, RiIsPartition a b P₂ →
        riUpperIntegral (fun x => f x + g x) a b - riUpperSum g P₂ ≤ riUpperIntegral f a b :=
      fun P₂ hP₂ => le_riUpperIntegral hab fun P₁ hP₁ => by
        obtain ⟨hR, h1R, h2R⟩ := ri_common_refinement hP₁ hP₂
        have r1 := ri_refinement hf.1 hP₁ hR h1R
        have r2 := ri_refinement hg.1 hP₂ hR h2R
        have s := ri_add_sums hf.1 hg.1 hR
        have := riUpperIntegral_le_riUpperSum hfg hR
        linarith [r1.2.2, r2.2.2, s.2]
    have h2 : riUpperIntegral (fun x => f x + g x) a b - riUpperIntegral f a b ≤
        riUpperIntegral g a b :=
      le_riUpperIntegral hab fun P₂ hP₂ => by linarith [h1 P₂ hP₂]
    linarith
  have hLU := riLowerIntegral_le_riUpperIntegral hfg hab
  have ef := hf.2
  have eg := hg.2
  refine ⟨⟨hfg, by linarith⟩, ?_⟩
  simp only [riIntegral]
  linarith

/-- The lower and the upper integral are additive over intervals. -/
theorem ri_integrals_split {h : ℝ → ℝ} {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hh : RiBounded h a b) :
    riLowerIntegral h a b = riLowerIntegral h a c + riLowerIntegral h c b ∧
      riUpperIntegral h a b = riUpperIntegral h a c + riUpperIntegral h c b := by
  have hab := hac.trans hcb
  have hc : c ∈ Icc a b := ⟨hac, hcb⟩
  have h1 : RiBounded h a c := hh.mono (Icc_subset_Icc le_rfl hcb)
  have h2 : RiBounded h c b := hh.mono (Icc_subset_Icc hac le_rfl)
  -- the sums of a partition that contains `c`
  have hsplit : ∀ P, RiIsPartition a b P → c ∈ P →
      riLowerSum h P = riLowerSum h (P.filter (· ≤ c)) + riLowerSum h (P.filter (c ≤ ·)) ∧
      riUpperSum h P = riUpperSum h (P.filter (· ≤ c)) + riUpperSum h (P.filter (c ≤ ·)) :=
    fun P hP hcP => ⟨riPieceSum_split hcP (by simp), riPieceSum_split hcP (by simp)⟩
  have hjoin : ∀ P₁ P₂, RiIsPartition a c P₁ → RiIsPartition c b P₂ →
      RiIsPartition a b (P₁ ∪ P₂) ∧
      riLowerSum h (P₁ ∪ P₂) = riLowerSum h P₁ + riLowerSum h P₂ ∧
      riUpperSum h (P₁ ∪ P₂) = riUpperSum h P₁ + riUpperSum h P₂ := fun P₁ P₂ hP₁ hP₂ => by
    obtain ⟨hP, hcP, e1, e2⟩ := riIsPartition_join hP₁ hP₂
    obtain ⟨s1, s2⟩ := hsplit _ hP hcP
    rw [e1, e2] at s1 s2
    exact ⟨hP, s1, s2⟩
  constructor
  · apply le_antisymm
    · refine riLowerIntegral_le hab fun P hP => ?_
      have hP' := hP.insert hc
      have r := ri_refinement hh hP hP' (Finset.subset_insert c P)
      obtain ⟨s1, -⟩ := hsplit _ hP' (Finset.mem_insert_self c P)
      have l1 := riLowerSum_le_riLowerIntegral h1 (hP'.filter_le (Finset.mem_insert_self c P))
      have l2 := riLowerSum_le_riLowerIntegral h2 (hP'.filter_ge (Finset.mem_insert_self c P))
      linarith [r.1]
    · have k1 : ∀ P₂, RiIsPartition c b P₂ →
          riLowerIntegral h a c ≤ riLowerIntegral h a b - riLowerSum h P₂ :=
        fun P₂ hP₂ => riLowerIntegral_le hac fun P₁ hP₁ => by
          obtain ⟨hP, s, -⟩ := hjoin P₁ P₂ hP₁ hP₂
          linarith [riLowerSum_le_riLowerIntegral hh hP]
      have k2 : riLowerIntegral h c b ≤ riLowerIntegral h a b - riLowerIntegral h a c :=
        riLowerIntegral_le hcb fun P₂ hP₂ => by linarith [k1 P₂ hP₂]
      linarith
  · apply le_antisymm
    · have k1 : ∀ P₂, RiIsPartition c b P₂ →
          riUpperIntegral h a b - riUpperSum h P₂ ≤ riUpperIntegral h a c :=
        fun P₂ hP₂ => le_riUpperIntegral hac fun P₁ hP₁ => by
          obtain ⟨hP, -, s⟩ := hjoin P₁ P₂ hP₁ hP₂
          linarith [riUpperIntegral_le_riUpperSum hh hP]
      have k2 : riUpperIntegral h a b - riUpperIntegral h a c ≤ riUpperIntegral h c b :=
        le_riUpperIntegral hcb fun P₂ hP₂ => by linarith [k1 P₂ hP₂]
      linarith
    · refine le_riUpperIntegral hab fun P hP => ?_
      have hP' := hP.insert hc
      have r := ri_refinement hh hP hP' (Finset.subset_insert c P)
      obtain ⟨-, s2⟩ := hsplit _ hP' (Finset.mem_insert_self c P)
      have l1 := riUpperIntegral_le_riUpperSum h1 (hP'.filter_le (Finset.mem_insert_self c P))
      have l2 := riUpperIntegral_le_riUpperSum h2 (hP'.filter_ge (Finset.mem_insert_self c P))
      linarith [r.2.2]

theorem ri_additivity {h : ℝ → ℝ} {a b c : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hh : RiBounded h a b) :
    (RiIntegrable h a b ↔ RiIntegrable h a c ∧ RiIntegrable h c b) ∧
      (RiIntegrable h a b → riIntegral h a b = riIntegral h a c + riIntegral h c b) := by
  have h1 : RiBounded h a c := hh.mono (Icc_subset_Icc le_rfl hcb)
  have h2 : RiBounded h c b := hh.mono (Icc_subset_Icc hac le_rfl)
  obtain ⟨eL, eU⟩ := ri_integrals_split hac hcb hh
  have l1 := riLowerIntegral_le_riUpperIntegral h1 hac
  have l2 := riLowerIntegral_le_riUpperIntegral h2 hcb
  refine ⟨⟨fun hI => ?_, fun hI => ⟨hh, ?_⟩⟩, fun _ => eL⟩
  · have := hI.2
    exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
  · rw [eL, eU, hI.1.2, hI.2.2]

theorem ri_integral_mono {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : RiIntegrable f a b)
    (hg : RiIntegrable g a b) (hfg : ∀ x ∈ Icc a b, f x ≤ g x) :
    riIntegral f a b ≤ riIntegral g a b := by
  obtain ⟨B, hB⟩ := hf.1
  refine riLowerIntegral_le hab fun P hP => ?_
  refine le_trans ?_ (riLowerSum_le_riLowerIntegral hg.1 hP)
  refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_
    (sub_nonneg.mpr (le_riNext P x))
  exact le_riInf (le_riNext P x) fun z hz =>
    (riInf_le (hP.piece_bound hB hx) hz).trans (hfg z (hP.piece_subset hx hz))

theorem RiIntegrable.abs {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : RiIntegrable f a b) :
    RiIntegrable (fun x => |f x|) a b := by
  obtain ⟨B, hB⟩ := hf.1
  have hB' : ∀ x ∈ Icc a b, |(fun x => |f x|) x| ≤ B := fun x hx => by
    simpa only [abs_abs] using hB x hx
  refine (ri_riemann_criterion hab ⟨B, hB'⟩).mpr fun ε hε => ?_
  obtain ⟨P, hP, hgap⟩ := (ri_riemann_criterion hab hf.1).mp hf ε hε
  refine ⟨P, hP, lt_of_le_of_lt ?_ hgap⟩
  rw [riUpperSum_sub_riLowerSum, riUpperSum_sub_riLowerSum]
  refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_
    (sub_nonneg.mpr (le_riNext P x))
  have hpb := hP.piece_bound hB hx
  exact ri_osc_le (J := Icc x (riNext P x)) ⟨x, le_rfl, le_riNext P x⟩ fun s hs t ht =>
    (abs_abs_sub_abs_le_abs_sub (f s) (f t)).trans (ri_abs_sub_le_osc hpb hs ht)

/-- Properties of the integral: let `f` and `g` be integrable on `[a, b]`, and let `c` be a real
number.

1. Linearity. The functions `f + g` and `c f` are integrable, `∫_a^b (f + g) = ∫_a^b f + ∫_a^b g`
   and `∫_a^b c f = c ∫_a^b f`.
2. Additivity. For `a < c' < b`, a bounded function `h` is integrable on `[a, b]` if and only if
   it is integrable on `[a, c']` and on `[c', b]`, and then `∫_a^b h = ∫_a^c' h + ∫_c'^b h`.
3. Order. If `f(x) ≤ g(x)` for all `x ∈ [a, b]`, then `∫_a^b f ≤ ∫_a^b g`.
4. Absolute value. The function `|f|` is integrable.

In Lean: `a < b` as in the chapter, and the four parts make a conjunction. -/
@[book "thm:integral-properties"]
theorem ri_integral_properties {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : RiIntegrable f a b)
    (hg : RiIntegrable g a b) (c : ℝ) :
    (RiIntegrable (fun x => f x + g x) a b ∧
        riIntegral (fun x => f x + g x) a b = riIntegral f a b + riIntegral g a b ∧
        RiIntegrable (fun x => c * f x) a b ∧
        riIntegral (fun x => c * f x) a b = c * riIntegral f a b) ∧
      (∀ c' ∈ Ioo a b, ∀ h : ℝ → ℝ, RiBounded h a b →
        (RiIntegrable h a b ↔ RiIntegrable h a c' ∧ RiIntegrable h c' b) ∧
        (RiIntegrable h a b → riIntegral h a b = riIntegral h a c' + riIntegral h c' b)) ∧
      ((∀ x ∈ Icc a b, f x ≤ g x) → riIntegral f a b ≤ riIntegral g a b) ∧
      RiIntegrable (fun x => |f x|) a b :=
  ⟨⟨(hf.add hab.le hg).1, (hf.add hab.le hg).2, (hf.const_mul c).1, (hf.const_mul c).2⟩,
    fun _ hc' _ hh => ri_additivity hc'.1.le hc'.2.le hh,
    ri_integral_mono hab.le hf hg, hf.abs hab.le⟩

/-- The integral bounds `m (b - a) ≤ ∫_a^b f ≤ M (b - a)` when `m ≤ f(x) ≤ M` on `[a, b]`. -/
theorem RiIntegrable.integral_bounds {f : ℝ → ℝ} {a b m M : ℝ} (hab : a ≤ b)
    (hf : RiIntegrable f a b) (hm : ∀ x ∈ Icc a b, m ≤ f x) (hM : ∀ x ∈ Icc a b, f x ≤ M) :
    m * (b - a) ≤ riIntegral f a b ∧ riIntegral f a b ≤ M * (b - a) := by
  obtain ⟨B, hB⟩ := hf.1
  have hP := riIsPartition_pair hab
  have h := ri_sum_bounds hB hP hm hM
  have h' := hf.sum_bounds hP
  exact ⟨h.1.trans h'.1, h'.2.trans h.2.2⟩

/-- The integral of a function `f ≥ 0` is at least `0`. -/
theorem RiIntegrable.integral_nonneg {f : ℝ → ℝ} {a b : ℝ} (hf : RiIntegrable f a b)
    (hab : a ≤ b) (h0 : ∀ x ∈ Icc a b, 0 ≤ f x) : 0 ≤ riIntegral f a b := by
  obtain ⟨B, hB⟩ := hf.1
  have := (hf.integral_bounds hab h0 fun x hx => (abs_le.mp (hB x hx)).2).1
  linarith

/-! ### The mean value theorem for integrals -/

/-- Mean value theorem for integrals: let `f` be continuous on `[a, b]`. Then there is a point
`c ∈ [a, b]` with `∫_a^b f = f(c) (b - a)`.

In Lean: `a < b` as in the chapter. -/
@[book "prop:mean-value-integral"]
theorem ri_mean_value_integral {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) : ∃ c ∈ Icc a b, riIntegral f a b = f c * (b - a) := by
  have hI := ri_continuous_integrable hab hf
  obtain ⟨t, ht, s, hs, hst⟩ := ivl_extreme_value hab.le hf
  have hb := hI.integral_bounds hab.le (fun x hx => (hst x hx).1) fun x hx => (hst x hx).2
  have hba : 0 < b - a := sub_pos.mpr hab
  have hμ : riIntegral f a b / (b - a) ∈ uIcc (f s) (f t) := by
    refine Icc_subset_uIcc ⟨?_, ?_⟩
    · rw [le_div_iff₀ hba]
      exact hb.1
    · rw [div_le_iff₀ hba]
      exact hb.2
  have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
  obtain ⟨c, hc, hfc⟩ := intermediate_value_uIcc (hf.mono hsub) hμ
  refine ⟨c, hsub hc, ?_⟩
  rw [hfc]
  field_simp

/-- Mean value theorem with a weight: let `f` and `g` be continuous on `[a, b]`, with
`g(x) ≥ 0` for all `x`. Then there is a point `c ∈ [a, b]` with `∫_a^b f g = f(c) ∫_a^b g`.

In Lean: `a < b` as in the chapter. -/
@[book "prop:ri-weighted-mean-value"]
theorem ri_weighted_mean_value {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hg0 : ∀ x ∈ Icc a b, 0 ≤ g x) :
    ∃ c ∈ Icc a b, riIntegral (fun x => f x * g x) a b = f c * riIntegral g a b := by
  have hgI := ri_continuous_integrable hab hg
  have hfgI := ri_continuous_integrable hab (hf.mul hg)
  obtain ⟨t, ht, s, hs, hst⟩ := ivl_extreme_value hab.le hf
  obtain ⟨hsI, hsE⟩ := hgI.const_mul (f s)
  obtain ⟨htI, htE⟩ := hgI.const_mul (f t)
  have h1 : f s * riIntegral g a b ≤ riIntegral (fun x => f x * g x) a b := by
    rw [← hsE]
    exact ri_integral_mono hab.le hsI hfgI fun x hx =>
      mul_le_mul_of_nonneg_right (hst x hx).1 (hg0 x hx)
  have h2 : riIntegral (fun x => f x * g x) a b ≤ f t * riIntegral g a b := by
    rw [← htE]
    exact ri_integral_mono hab.le hfgI htI fun x hx =>
      mul_le_mul_of_nonneg_right (hst x hx).2 (hg0 x hx)
  rcases (hgI.integral_nonneg hab.le hg0).lt_or_eq with hpos | hzero
  · have hμ : riIntegral (fun x => f x * g x) a b / riIntegral g a b ∈ uIcc (f s) (f t) := by
      refine Icc_subset_uIcc ⟨?_, ?_⟩
      · rw [le_div_iff₀ hpos]
        exact h1
      · rw [div_le_iff₀ hpos]
        exact h2
    have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
    obtain ⟨c, hc, hfc⟩ := intermediate_value_uIcc (hf.mono hsub) hμ
    refine ⟨c, hsub hc, ?_⟩
    rw [hfc]
    field_simp
  · rw [← hzero] at h1 h2
    refine ⟨a, ⟨le_rfl, hab.le⟩, ?_⟩
    rw [← hzero]
    linarith

/-- A positive value gives a positive integral: let `f` be continuous on `[a, b]` with
`f(x) ≥ 0` for all `x`, and `f(x₀) > 0` for some `x₀ ∈ [a, b]`. Then `∫_a^b f > 0`.

In Lean: `a < b` as in the chapter. The proof splits `[a, b]` at the ends of a short interval
`[p, q]` around `x₀` on which `f > f(x₀) / 2`, instead of using a step function. -/
@[book "prop:ri-positive-integral"]
theorem ri_positive_integral {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hf0 : ∀ x ∈ Icc a b, 0 ≤ f x) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc a b) (hpos : 0 < f x₀) : 0 < riIntegral f a b := by
  have hI := ri_continuous_integrable hab hf
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hf x₀ hx₀) (f x₀ / 2)
    (half_pos hpos)
  set p := max a (x₀ - δ / 2) with hp
  set q := min b (x₀ + δ / 2) with hq
  have hap : a ≤ p := le_max_left _ _
  have hqb : q ≤ b := min_le_left _ _
  have hpq : p < q :=
    max_lt (lt_min hab (by linarith [hx₀.1])) (lt_min (by linarith [hx₀.2]) (by linarith))
  have hmid : ∀ x ∈ Icc p q, f x₀ / 2 ≤ f x := by
    intro x hx
    have hxab : x ∈ Icc a b := ⟨hap.trans hx.1, hx.2.trans hqb⟩
    have h1 : x₀ - δ / 2 ≤ x := (le_max_right _ _).trans hx.1
    have h2 : x ≤ x₀ + δ / 2 := hx.2.trans (min_le_right _ _)
    have hd := hclose hxab (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hd.1]
  obtain ⟨hsplit1, hsum1⟩ := ri_additivity hap (hpq.le.trans hqb) hI.1
  obtain ⟨hIap, hIpb⟩ := hsplit1.mp hI
  obtain ⟨hsplit2, hsum2⟩ := ri_additivity hpq.le hqb hIpb.1
  obtain ⟨hIpq, hIqb⟩ := hsplit2.mp hIpb
  have n1 := hIap.integral_nonneg hap fun x hx => hf0 x ⟨hx.1, hx.2.trans (hpq.le.trans hqb)⟩
  have n3 := hIqb.integral_nonneg hqb fun x hx => hf0 x ⟨hap.trans (hpq.le.trans hx.1), hx.2⟩
  obtain ⟨B, hB⟩ := hIpq.1
  have n2 := (hIpq.integral_bounds hpq.le hmid fun x hx => (abs_le.mp (hB x hx)).2).1
  have : 0 < f x₀ / 2 * (q - p) := mul_pos (half_pos hpos) (sub_pos.mpr hpq)
  rw [hsum1 hI, hsum2 hIpb]
  linarith

/-! ### Riemann sums -/

/-- Riemann sum: let `P = {x₀, …, xₙ}` be a partition of `[a, b]`. A choice of points
`tₖ ∈ [xₖ₋₁, xₖ]`, one in each piece, is a set of tags, and `P` with the tags `t` is a tagged
partition.

In Lean: the tag of the piece `[x, riNext P x]` is `t x`, a function of the left end. -/
@[book "def:riemann-sum"]
def RiIsTags (P : Finset ℝ) (t : ℝ → ℝ) : Prop :=
  ∀ x ∈ P, t x ∈ Icc x (riNext P x)

/-- Riemann sum: the Riemann sum of `f` for the tagged partition `(P, t)` is
`S(f, P, t) = Σₖ f(tₖ) Δxₖ`.

In Lean: the sum runs over the left ends `x ∈ P`, with the tag `t x`. -/
@[book "def:riemann-sum"]
noncomputable def riRiemannSum (f : ℝ → ℝ) (P : Finset ℝ) (t : ℝ → ℝ) : ℝ :=
  riPieceSum P fun x y => f (t x) * (y - x)

/-- Each Riemann sum lies between the lower and the upper sum: `L(f, P) ≤ S(f, P, t) ≤ U(f, P)`.
-/
theorem riRiemannSum_bounds {f : ℝ → ℝ} {a b : ℝ} (hf : RiBounded f a b) {P : Finset ℝ}
    (hP : RiIsPartition a b P) {t : ℝ → ℝ} (ht : RiIsTags P t) :
    riLowerSum f P ≤ riRiemannSum f P t ∧ riRiemannSum f P t ≤ riUpperSum f P := by
  obtain ⟨B, hB⟩ := hf
  constructor
  · refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_
      (sub_nonneg.mpr (le_riNext P x))
    exact riInf_le (hP.piece_bound hB hx) (ht x hx)
  · refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_
      (sub_nonneg.mpr (le_riNext P x))
    exact le_riSup (hP.piece_bound hB hx) (ht x hx)

/-- Mesh: the mesh of a partition `P` is the width of its widest piece,
`mesh(P) = max {Δxₖ : k = 1, …, n}`.

In Lean: the maximum runs over the widths `riNext P x - x` of the pieces with the left end
`x ∈ P`; the zero width of the last point does not change it. -/
@[book "def:mesh"]
noncomputable def riMesh (P : Finset ℝ) : ℝ :=
  sSup ((fun x => riNext P x - x) '' (P : Set ℝ))

theorem riMesh_lt_iff {P : Finset ℝ} (hP : P.Nonempty) {δ : ℝ} :
    riMesh P < δ ↔ ∀ x ∈ P, riNext P x - x < δ := by
  rw [riMesh, Set.Finite.csSup_lt_iff (P.finite_toSet.image _)
    ((Finset.coe_nonempty.mpr hP).image _)]
  constructor
  · intro h x hx
    exact h _ (mem_image_of_mem _ (Finset.mem_coe.mpr hx))
  · rintro h _ ⟨x, hx, rfl⟩
    exact h x hx

theorem riMesh_nonneg {P : Finset ℝ} (hP : P.Nonempty) : 0 ≤ riMesh P := by
  obtain ⟨x, hx⟩ := hP
  refine le_trans (sub_nonneg.mpr (le_riNext P x)) (le_csSup ?_ ?_)
  · exact (P.finite_toSet.image _).bddAbove
  · exact mem_image_of_mem _ (Finset.mem_coe.mpr hx)

theorem riMesh_le {P : Finset ℝ} (hP : P.Nonempty) {c : ℝ} (h : ∀ x ∈ P, riNext P x - x ≤ c) :
    riMesh P ≤ c := by
  refine csSup_le ((Finset.coe_nonempty.mpr hP).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

/-- One step of the proof of `thm:riemann-sums-converge`: inserting points into a partition
whose pieces are shorter than `δ` moves the upper and the lower sum by at most `2 B δ` for each
point. -/
theorem ri_insert_estimate {f : ℝ → ℝ} {a b B δ : ℝ} (hB : ∀ z ∈ Icc a b, |f z| ≤ B)
    {P : Finset ℝ} (hP : RiIsPartition a b P) (hδ : ∀ x ∈ P, riNext P x - x < δ)
    {R : Finset ℝ} (hR : RiIsPartition a b R) (hPR : P ⊆ R) :
    riUpperSum f P - riUpperSum f R ≤ 2 * B * δ * ((R.card : ℝ) - P.card) ∧
      riLowerSum f R - riLowerSum f P ≤ 2 * B * δ * ((R.card : ℝ) - P.card) := by
  have key : (∀ z ∈ R, riNext R z - z < δ) ∧
      riUpperSum f P - riUpperSum f R ≤ 2 * B * δ * ((R.card : ℝ) - P.card) ∧
      riLowerSum f R - riLowerSum f P ≤ 2 * B * δ * ((R.card : ℝ) - P.card) := by
    refine ri_insert_induction hP (fun R => (∀ z ∈ R, riNext R z - z < δ) ∧
      riUpperSum f P - riUpperSum f R ≤ 2 * B * δ * ((R.card : ℝ) - P.card) ∧
      riLowerSum f R - riLowerSum f P ≤ 2 * B * δ * ((R.card : ℝ) - P.card))
      ⟨hδ, by simp, by simp⟩ ?_ hR hPR
    intro R y hR _ hy hyR ih
    obtain ⟨hfine, ihU, ihL⟩ := ih
    obtain ⟨u, hu, huy, hyv, hv, hwidth, hsum⟩ := riPieceSum_insert hR hy hyR
    have hcard : ((insert y R).card : ℝ) = R.card + 1 := by
      rw [Finset.card_insert_of_notMem hyR]
      push_cast
      ring
    have hB' : ∀ z ∈ Icc u (riNext R u), |f z| ≤ B := hR.piece_bound hB hu
    have hB1 : ∀ z ∈ Icc u y, |f z| ≤ B := fun z hz => hB' z ⟨hz.1, hz.2.trans hyv.le⟩
    have hB2 : ∀ z ∈ Icc y (riNext R u), |f z| ≤ B := fun z hz => hB' z ⟨huy.le.trans hz.1, hz.2⟩
    have s0 := riSup_bounds (huy.trans hyv).le hB'
    have s1 := riSup_bounds huy.le hB1
    have s2 := riSup_bounds hyv.le hB2
    have i0 := riInf_bounds (huy.trans hyv).le hB'
    have i1 := riInf_bounds huy.le hB1
    have i2 := riInf_bounds hyv.le hB2
    have hw := hfine u hu
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB' u ⟨le_rfl, (huy.trans hyv).le⟩)
    have hyu : 0 < y - u := sub_pos.mpr huy
    have hvy : 0 < riNext R u - y := sub_pos.mpr hyv
    refine ⟨fun z hz => ?_, ?_, ?_⟩
    · obtain ⟨w, hw', hle⟩ := hwidth z hz
      exact hle.trans_lt (hfine w hw')
    · simp only [riUpperSum, hsum] at ihU ⊢
      rw [hcard]
      nlinarith [mul_le_mul_of_nonneg_right s0.1 hyu.le, mul_le_mul_of_nonneg_right s0.2 hyu.le,
        mul_le_mul_of_nonneg_right s0.1 hvy.le, mul_le_mul_of_nonneg_right s0.2 hvy.le,
        mul_le_mul_of_nonneg_right s1.1 hyu.le, mul_le_mul_of_nonneg_right s1.2 hyu.le,
        mul_le_mul_of_nonneg_right s2.1 hvy.le, mul_le_mul_of_nonneg_right s2.2 hvy.le,
        mul_le_mul_of_nonneg_left hw.le hB0]
    · simp only [riLowerSum, hsum] at ihL ⊢
      rw [hcard]
      nlinarith [mul_le_mul_of_nonneg_right i0.1 hyu.le, mul_le_mul_of_nonneg_right i0.2 hyu.le,
        mul_le_mul_of_nonneg_right i0.1 hvy.le, mul_le_mul_of_nonneg_right i0.2 hvy.le,
        mul_le_mul_of_nonneg_right i1.1 hyu.le, mul_le_mul_of_nonneg_right i1.2 hyu.le,
        mul_le_mul_of_nonneg_right i2.1 hvy.le, mul_le_mul_of_nonneg_right i2.2 hvy.le,
        mul_le_mul_of_nonneg_left hw.le hB0]
  exact key.2

/-- Tags near the supremum and near the infimum of `f` on each piece. -/
theorem ri_exists_tags (f : ℝ → ℝ) (P : Finset ℝ) {η : ℝ} (hη : 0 < η) :
    (∃ t, RiIsTags P t ∧ ∀ x, riSup f x (riNext P x) - η < f (t x)) ∧
      ∃ t, RiIsTags P t ∧ ∀ x, f (t x) < riInf f x (riNext P x) + η := by
  have hne : ∀ x, (f '' Icc x (riNext P x)).Nonempty := fun x =>
    (nonempty_Icc.mpr (le_riNext P x)).image f
  constructor
  · have h : ∀ x, ∃ z ∈ Icc x (riNext P x), riSup f x (riNext P x) - η < f z := fun x => by
      obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := exists_lt_of_lt_csSup (hne x)
        (sub_lt_self (riSup f x (riNext P x)) hη)
      exact ⟨z, hz, h⟩
    choose t ht hft using h
    exact ⟨t, fun x _ => ht x, hft⟩
  · have h : ∀ x, ∃ z ∈ Icc x (riNext P x), f z < riInf f x (riNext P x) + η := fun x => by
      obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := exists_lt_of_csInf_lt (hne x)
        (lt_add_of_pos_right (riInf f x (riNext P x)) hη)
      exact ⟨z, hz, h⟩
    choose t ht hft using h
    exact ⟨t, fun x _ => ht x, hft⟩

/-- Riemann sums converge to the integral: let `f` be bounded on `[a, b]`, and let `I` be a real
number. The following are equivalent.

1. The function `f` is integrable on `[a, b]`, and `∫_a^b f = I`.
2. For each `ε > 0` there is a `δ > 0` such that `|S(f, P, t) - I| < ε` for each partition `P`
   with `mesh(P) < δ` and each choice of tags `t`.

In Lean: `a < b` as in the chapter. -/
@[book "thm:riemann-sums-converge"]
theorem ri_riemann_sums_converge {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : RiBounded f a b)
    (I : ℝ) :
    (RiIntegrable f a b ∧ riIntegral f a b = I) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ P, RiIsPartition a b P → riMesh P < δ → ∀ t, RiIsTags P t →
        |riRiemannSum f P t - I| < ε := by
  constructor
  · rintro ⟨hI, rfl⟩ ε hε
    obtain ⟨B₀, hB₀⟩ := hf
    set B := max B₀ 1 with hBdef
    have hB : ∀ z ∈ Icc a b, |f z| ≤ B := fun z hz => (hB₀ z hz).trans (le_max_left _ _)
    have hBpos : 0 < B := lt_of_lt_of_le one_pos (le_max_right _ _)
    obtain ⟨P₀, hP₀, hgap⟩ := (ri_riemann_criterion hab.le hI.1).mp hI (ε / 2) (half_pos hε)
    set N : ℝ := (P₀.card : ℝ) with hN
    have hNpos : 0 < N := by
      rw [hN]
      exact_mod_cast Finset.card_pos.mpr hP₀.nonempty
    refine ⟨ε / (8 * B * N), by positivity, fun P hP hmesh t ht => ?_⟩
    rw [riMesh_lt_iff hP.nonempty] at hmesh
    have hR := hP.union hP₀
    obtain ⟨eU, eL⟩ := ri_insert_estimate hB hP hmesh hR Finset.subset_union_left
    have hcard : ((P ∪ P₀).card : ℝ) - P.card ≤ N := by
      have := Finset.card_union_le P P₀
      rw [hN]
      have : ((P ∪ P₀).card : ℝ) ≤ P.card + P₀.card := by exact_mod_cast this
      linarith
    have hδN : 2 * B * (ε / (8 * B * N)) * (((P ∪ P₀).card : ℝ) - P.card) ≤ ε / 4 := by
      calc 2 * B * (ε / (8 * B * N)) * (((P ∪ P₀).card : ℝ) - P.card)
          ≤ 2 * B * (ε / (8 * B * N)) * N :=
            mul_le_mul_of_nonneg_left hcard (by positivity)
        _ = ε / 4 := by field_simp; ring
    have r := ri_refinement ⟨B, hB⟩ hP₀ hR Finset.subset_union_right
    have hS := riRiemannSum_bounds ⟨B, hB⟩ hP ht
    have hb := hI.sum_bounds hP₀
    rw [abs_lt]
    constructor <;> linarith [r.1, r.2.2]
  · intro h
    have hba : 0 < b - a := sub_pos.mpr hab
    refine ri_integrable_of_squeeze hab.le hf fun ε hε => ?_
    obtain ⟨δ, hδ, hS⟩ := h (ε / 2) (half_pos hε)
    obtain ⟨P, hP, hfine⟩ := ri_exists_fine hab hδ
    have hmesh : riMesh P < δ := (riMesh_lt_iff hP.nonempty).mpr hfine
    obtain ⟨η, hη, e⟩ : ∃ η, 0 < η ∧ η * (b - a) = ε / 4 :=
      ⟨ε / (4 * (b - a)), by positivity, by field_simp⟩
    obtain ⟨⟨t, ht, hft⟩, ⟨s, hs, hfs⟩⟩ := ri_exists_tags f P hη
    have hw := riPieceSum_width hP
    have hU : riUpperSum f P ≤ riRiemannSum f P t + η * (b - a) := by
      rw [← hw]
      simp only [riUpperSum, riRiemannSum, riPieceSum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have := mul_le_mul_of_nonneg_right (hft x).le (sub_nonneg.mpr (le_riNext P x))
      linarith
    have hL : riRiemannSum f P s ≤ riLowerSum f P + η * (b - a) := by
      rw [← hw]
      simp only [riLowerSum, riRiemannSum, riPieceSum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have := mul_le_mul_of_nonneg_right (hfs x).le (sub_nonneg.mpr (le_riNext P x))
      linarith
    have h1 := abs_lt.mp (hS P hP hmesh t ht)
    have h2 := abs_lt.mp (hS P hP hmesh s hs)
    exact ⟨P, hP, by linarith [h2.1], by linarith [h1.2]⟩

/-- The Riemann sum of the partition into `n + 1` equal pieces with the right ends as tags. -/
theorem riRiemannSum_equal {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (n : ℕ) :
    riRiemannSum f (riEqualPartition a b (n + 1)) (riNext (riEqualPartition a b (n + 1))) =
      (b - a) / ↑(n + 1) * ∑ k ∈ Finset.Icc 1 (n + 1), f (a + k * ((b - a) / ↑(n + 1))) := by
  set P := riEqualPartition a b (n + 1) with hP
  set h := (b - a) / ↑(n + 1) with hh
  have hpos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr n.succ_pos)
  have hinj : Set.InjOn (fun k : ℕ => a + k * h) ↑(Finset.range (n + 1 + 1)) := by
    intro i _ j _ hij
    have hij' : (i : ℝ) * h = j * h := by
      simp only at hij
      linarith
    exact_mod_cast mul_right_cancel₀ hpos.ne' hij'
  have hshift : ∀ m : ℕ, ∑ k ∈ Finset.range m, f (a + (k + 1 : ℕ) * h) =
      ∑ k ∈ Finset.Icc 1 m, f (a + k * h) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
  have hlast : riNext P (a + ↑(n + 1) * h) = a + ↑(n + 1) * h := by
    refine riNext_of_forall_le fun z hz => ?_
    obtain ⟨j, hj, rfl⟩ := mem_riEqualPartition.mp hz
    have hj' : (j : ℝ) ≤ ↑(n + 1) := Nat.cast_le.mpr hj
    have := mul_le_mul_of_nonneg_right hj' hpos.le
    change a + ↑j * h ≤ a + ↑(n + 1) * h
    linarith
  have e1 : riRiemannSum f P (riNext P) = ∑ k ∈ Finset.range (n + 1 + 1),
      f (riNext P (a + k * h)) * (riNext P (a + k * h) - (a + k * h)) :=
    Finset.sum_image hinj
  rw [e1, Finset.sum_range_succ, hlast, sub_self, mul_zero, add_zero, ← hshift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have e : riNext P (a + k * h) = a + (k + 1) * h :=
    riEqualPartition_next hab (Finset.mem_range.mp hk)
  rw [e]
  push_cast
  ring

/-- Limits of Riemann sums: let `f` be integrable on `[a, b]`, and let `(Pₙ, t⁽ⁿ⁾)` be tagged
partitions with `mesh(Pₙ) → 0`. Then `S(f, Pₙ, t⁽ⁿ⁾) → ∫_a^b f`. In particular, for equal pieces
and right ends as tags, `lim_{n → ∞} (b - a) / n · Σ_{k=1}^{n} f(a + k (b - a) / n) = ∫_a^b f`.

In Lean: `a < b` as in the chapter, and the two parts make a conjunction. -/
@[book "cor:ri-riemann-sequence"]
theorem ri_riemann_sequence {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : RiIntegrable f a b) :
    (∀ (P : ℕ → Finset ℝ) (t : ℕ → ℝ → ℝ), (∀ n, RiIsPartition a b (P n)) →
      (∀ n, RiIsTags (P n) (t n)) → Tendsto (fun n => riMesh (P n)) atTop (𝓝 0) →
      Tendsto (fun n => riRiemannSum f (P n) (t n)) atTop (𝓝 (riIntegral f a b))) ∧
    Tendsto (fun n : ℕ => (b - a) / n * ∑ k ∈ Finset.Icc 1 n, f (a + k * ((b - a) / n)))
      atTop (𝓝 (riIntegral f a b)) := by
  have hseq : ∀ (P : ℕ → Finset ℝ) (t : ℕ → ℝ → ℝ), (∀ n, RiIsPartition a b (P n)) →
      (∀ n, RiIsTags (P n) (t n)) → Tendsto (fun n => riMesh (P n)) atTop (𝓝 0) →
      Tendsto (fun n => riRiemannSum f (P n) (t n)) atTop (𝓝 (riIntegral f a b)) := by
    intro P t hP ht hmesh
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hS⟩ := (ri_riemann_sums_converge hab hf.1 _).mp ⟨hf, rfl⟩ ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hmesh δ hδ
    refine ⟨N, fun n hn => ?_⟩
    have hm := hN n hn
    rw [Real.dist_eq, sub_zero] at hm
    rw [Real.dist_eq]
    exact hS (P n) (hP n) ((le_abs_self _).trans_lt hm) (t n) (ht n)
  refine ⟨hseq, ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  have hP : ∀ n : ℕ, RiIsPartition a b (riEqualPartition a b (n + 1)) := fun n =>
    riEqualPartition_isPartition hab.le n.succ_pos
  have hmesh : Tendsto (fun n : ℕ => riMesh (riEqualPartition a b (n + 1))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => (b - a) / ↑(n + 1)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_const_div_atTop_nhds_zero_nat (b - a))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => riMesh_nonneg (hP n).nonempty) fun n => ?_
    exact riMesh_le (hP n).nonempty fun x hx => riEqualPartition_width hab n.succ_pos hx
  have h := hseq _ (fun n => riNext (riEqualPartition a b (n + 1))) hP
    (fun n x _ => ⟨le_riNext _ x, le_rfl⟩) hmesh
  simp only [riRiemannSum_equal hab] at h
  exact h

/-! ### Dirichlet's function -/

theorem ri_dirichlet_bounds (x : ℝ) : 0 ≤ contDirichlet x ∧ contDirichlet x ≤ 1 := by
  unfold contDirichlet
  by_cases h : x ∈ Set.range ((↑) : ℚ → ℝ)
  · rw [Set.indicator_of_mem h]
    norm_num
  · rw [Set.indicator_of_notMem h]
    norm_num

/-- Dirichlet's function is not integrable: on each interval `[a, b]` with `a < b`, Dirichlet's
function has `L(D, P) = 0` and `U(D, P) = b - a` for each partition `P`. So
`L(D) = 0 < b - a = U(D)`, and `D` is not integrable on `[a, b]`.

In Lean: Dirichlet's function is `contDirichlet` of Chapter 5. -/
@[book "prop:ri-dirichlet"]
theorem ri_dirichlet {a b : ℝ} (hab : a < b) :
    (∀ P, RiIsPartition a b P → riLowerSum contDirichlet P = 0 ∧
      riUpperSum contDirichlet P = b - a) ∧
    riLowerIntegral contDirichlet a b = 0 ∧ riUpperIntegral contDirichlet a b = b - a ∧
    ¬RiIntegrable contDirichlet a b := by
  have hB : ∀ z ∈ Icc a b, |contDirichlet z| ≤ 1 := fun z _ =>
    abs_le.mpr ⟨by linarith [(ri_dirichlet_bounds z).1], (ri_dirichlet_bounds z).2⟩
  have hbd : RiBounded contDirichlet a b := ⟨1, hB⟩
  have hpiece : ∀ x y, x ≤ y → riInf contDirichlet x y * (y - x) = 0 ∧
      riSup contDirichlet x y * (y - x) = y - x := by
    intro x y hxy
    rcases hxy.lt_or_eq with hlt | heq
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      obtain ⟨r, hr, hr1, hr2⟩ := exists_irrational_btwn hlt
      have hB' : ∀ z ∈ Icc x y, |contDirichlet z| ≤ 1 := fun z _ =>
        abs_le.mpr ⟨by linarith [(ri_dirichlet_bounds z).1], (ri_dirichlet_bounds z).2⟩
      have hinf : riInf contDirichlet x y = 0 := by
        apply le_antisymm
        · have := riInf_le hB' (z := r) ⟨hr1.le, hr2.le⟩
          rwa [contDirichlet_of_irrational hr] at this
        · exact le_riInf hxy fun z _ => (ri_dirichlet_bounds z).1
      have hsup : riSup contDirichlet x y = 1 := by
        apply le_antisymm
        · exact riSup_le hxy fun z _ => (ri_dirichlet_bounds z).2
        · have := le_riSup hB' (z := q) ⟨hq1.le, hq2.le⟩
          rwa [contDirichlet_rat] at this
      rw [hinf, hsup]
      constructor <;> ring
    · rw [heq, sub_self, mul_zero, mul_zero]
      exact ⟨rfl, rfl⟩
  have hsums : ∀ P, RiIsPartition a b P → riLowerSum contDirichlet P = 0 ∧
      riUpperSum contDirichlet P = b - a := by
    intro P hP
    constructor
    · exact Finset.sum_eq_zero fun x _ => (hpiece x _ (le_riNext P x)).1
    · rw [← riPieceSum_width hP]
      exact Finset.sum_congr rfl fun x _ => (hpiece x _ (le_riNext P x)).2
  have hpair := riIsPartition_pair hab.le
  have hL : riLowerIntegral contDirichlet a b = 0 :=
    le_antisymm (riLowerIntegral_le hab.le fun P hP => (hsums P hP).1.le)
      ((hsums _ hpair).1 ▸ riLowerSum_le_riLowerIntegral hbd hpair)
  have hU : riUpperIntegral contDirichlet a b = b - a :=
    le_antisymm ((hsums _ hpair).2 ▸ riUpperIntegral_le_riUpperSum hbd hpair)
      (le_riUpperIntegral hab.le fun P hP => (hsums P hP).2.ge)
  refine ⟨hsums, hL, hU, fun hI => ?_⟩
  have := hI.2
  rw [hL, hU] at this
  linarith

/-! ### Agreement with Mathlib's integral -/

/-- For an integrable function that Mathlib can integrate on `[a, b]`, the integral of the
chapter is Mathlib's `∫ x in a..b, f x`. -/
theorem riIntegral_eq_intervalIntegral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : RiIntegrable f a b) (hf' : IntervalIntegrable f MeasureTheory.volume a b) :
    riIntegral f a b = ∫ x in a..b, f x := by
  obtain ⟨B, hB⟩ := hf.1
  have hsub : ∀ {u v}, a ≤ u → u ≤ v → v ≤ b →
      IntervalIntegrable f MeasureTheory.volume u v := fun hau huv hvb =>
    hf'.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hau (huv.trans hvb))
      (Set.mem_uIcc_of_le (hau.trans huv) hvb))
  have htel : ∀ P, RiIsPartition a b P →
      riPieceSum P (fun x y => ∫ z in x..y, f z) = ∫ x in a..b, f x := fun P hP =>
    riPieceSum_telescope hP (fun x => intervalIntegral.integral_same)
      fun u y v hau huy hyv hvb =>
        (intervalIntegral.integral_add_adjacent_intervals (hsub hau huy.le (hyv.le.trans hvb))
          (hsub (hau.trans huy.le) hyv.le hvb)).symm
  have hconst : ∀ c x y : ℝ, ∫ _ in x..y, c = c * (y - x) := fun c x y => by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  apply le_antisymm
  · refine riLowerIntegral_le hab fun P hP => ?_
    rw [← htel P hP]
    refine Finset.sum_le_sum fun x hx => ?_
    have hxa := hP.2.2 x hx
    have hya := hP.next_mem hx
    change riInf f x (riNext P x) * (riNext P x - x) ≤ ∫ z in x..riNext P x, f z
    rw [← hconst]
    exact intervalIntegral.integral_mono_on (le_riNext P x) intervalIntegrable_const
      (hsub hxa.1 (le_riNext P x) hya.2) fun z hz => riInf_le (hP.piece_bound hB hx) hz
  · rw [hf.integral_eq_upper]
    refine le_riUpperIntegral hab fun P hP => ?_
    rw [← htel P hP]
    refine Finset.sum_le_sum fun x hx => ?_
    have hxa := hP.2.2 x hx
    have hya := hP.next_mem hx
    change ∫ z in x..riNext P x, f z ≤ riSup f x (riNext P x) * (riNext P x - x)
    rw [← hconst]
    exact intervalIntegral.integral_mono_on (le_riNext P x)
      (hsub hxa.1 (le_riNext P x) hya.2) intervalIntegrable_const
      fun z hz => le_riSup (hP.piece_bound hB hx) hz

/-- A continuous function on `[a, b]` is integrable, and its integral is Mathlib's
`∫ x in a..b, f x`. -/
theorem riIntegral_eq_intervalIntegral_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) :
    RiIntegrable f a b ∧ riIntegral f a b = ∫ x in a..b, f x :=
  ⟨ri_continuous_integrable hab hf, riIntegral_eq_intervalIntegral hab.le
    (ri_continuous_integrable hab hf) (hf.intervalIntegrable_of_Icc hab.le)⟩

end Math3.N1
