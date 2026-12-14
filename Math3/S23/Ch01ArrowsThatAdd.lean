/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Module
import Mathlib.LinearAlgebra.Ray
import Math3.Core

/-!
# S23 Chapter 1: Arrows that add

The plane of the chapter is an affine space: a set `P` of points with a real vector space `V`
of translations that acts on it. The vector of the directed segment from `A` to `B` is
`B -ᵥ A`, and `v +ᵥ A` is the point to which the translation `v` moves `A`. Nothing here needs
the dimension of the plane except `two_directions`, which asks for dimension 2.

Each statement of the book has the attribute `@[book "<label>"]` with its label.
-/

namespace Math3.S23

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- A directed segment is an ordered pair of points, its start and
its end. -/
@[book "def:directed-segment"]
abbrev DirectedSegment (P : Type*) := P × P

/-- The vector of a directed segment is the translation that moves
its start to its end. -/
@[book "def:vector-of-segment"]
def DirectedSegment.vec (s : DirectedSegment P) : V := s.2 -ᵥ s.1

omit [Module ℝ V] in
/-- Part of `def:vector-of-segment`: the translation `B -ᵥ A` moves `A` to `B`. -/
theorem vec_moves_start_to_end (A B : P) : (B -ᵥ A : V) +ᵥ A = B :=
  vsub_vadd B A

/-- `AB = CD` if and only if `AD` and `BC` have the same
midpoint. -/
@[book "prop:equal-arrows-midpoint"]
theorem equal_arrows_iff_midpoint (A B C D : P) :
    (B -ᵥ A : V) = D -ᵥ C ↔ midpoint ℝ A D = midpoint ℝ B C := by
  rw [midpoint_eq_midpoint_iff_vsub_eq_vsub, ← neg_vsub_eq_vsub_rev B A,
    ← neg_vsub_eq_vsub_rev D C, neg_inj]

omit [Module ℝ V] in
/-- From each point there is exactly one arrow of a given
vector. -/
@[book "prop:arrow-from-any-point"]
theorem arrow_from_any_point (v : V) (A : P) : ∃! B : P, B -ᵥ A = v :=
  ⟨v +ᵥ A, vadd_vsub v A, fun B h => by rw [← h, vsub_vadd]⟩

/-- The sum of `u` and `v` is the translation "first `u`, then `v`": it moves each point `A`
to the point to which `v` moves the image of `A` under `u`. -/
@[book "def:vector-sum"]
def vectorSum (u v : V) (A : P) : P := v +ᵥ (u +ᵥ A)

omit [Module ℝ V] in
/-- The translation "first `u`, then `v`" is the translation by Mathlib's sum `u + v`. -/
theorem vector_sum_moves (u v : V) (A : P) : vectorSum u v A = (u + v) +ᵥ A := by
  rw [vectorSum, add_comm, add_vadd]

omit [Module ℝ V] in
/-- `AB + BC = AC`. -/
@[book "thm:triangle-rule"]
theorem triangle_rule (A B C : P) : (B -ᵥ A : V) + (C -ᵥ B) = C -ᵥ A := by
  rw [add_comm, vsub_add_vsub_cancel]

omit [Module ℝ V] in
/-- If `OACB` is a parallelogram, so that `AC = OB`, then
`OA + OB = OC`. The proof does not need the points to be off one line. -/
@[book "prop:parallelogram-rule"]
theorem parallelogram_rule (O A B C : P) (h : (C -ᵥ A : V) = B -ᵥ O) :
    (A -ᵥ O : V) + (B -ᵥ O) = C -ᵥ O := by
  rw [← h, triangle_rule]

omit [Module ℝ V] in
/-- Addition of vectors is commutative and associative, and `0` adds
nothing. -/
@[book "thm:addition-rules"]
theorem addition_rules (u v w : V) :
    u + v = v + u ∧ (u + v) + w = u + (v + w) ∧ u + 0 = u :=
  ⟨add_comm u v, add_assoc u v w, add_zero u⟩

/-- The opposite of the directed segment `AB` is the directed segment `BA`. -/
@[book "def:opposite-vector"]
def DirectedSegment.reverse (s : DirectedSegment P) : DirectedSegment P := (s.2, s.1)

omit [Module ℝ V] in
/-- The vector of the reversed segment is the opposite `-v` of Mathlib, and `u - v = u + (-v)`. -/
theorem reverse_vec (s : DirectedSegment P) (u : V) :
    (s.reverse.vec : V) = -s.vec ∧ u - s.vec = u + -(s.vec : V) :=
  ⟨(neg_vsub_eq_vsub_rev s.2 s.1).symm, sub_eq_add_neg u _⟩

omit [Module ℝ V] in
/-- The opposite of `AB` is `BA`. -/
theorem opposite_vector (A B : P) : -(B -ᵥ A : V) = A -ᵥ B :=
  neg_vsub_eq_vsub_rev B A

omit [Module ℝ V] in
/-- `OA - OB = BA`. -/
@[book "prop:difference-from-one-point"]
theorem difference_from_one_point (O A B : P) : (A -ᵥ O : V) - (B -ᵥ O) = A -ᵥ B :=
  vsub_sub_vsub_cancel_right A B O

/-- The multiple `t v` of a vector `v` by a real number `t`. -/
@[book "def:multiple-of-vector"]
def multiple (t : ℝ) (v : V) : V := t • v

/-- The multiple `t v` is the scalar multiple of Mathlib. Its length is `|t|` times the length
of `v`; it points the same way as `v` for `t > 0` and the opposite way for `t < 0`. -/
theorem norm_multiple {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (t : ℝ) (v : W) :
    multiple t v = t • v ∧ ‖multiple t v‖ = |t| * ‖v‖ ∧
      (0 < t → SameRay ℝ v (multiple t v)) ∧ (t < 0 → SameRay ℝ (-v) (multiple t v)) := by
  refine ⟨rfl, by rw [multiple, norm_smul, Real.norm_eq_abs], fun ht => ?_, fun ht => ?_⟩
  · exact SameRay.sameRay_pos_smul_right v ht
  · have : multiple t v = (-t) • -v := by rw [multiple, neg_smul_neg]
    rw [this]
    exact SameRay.sameRay_pos_smul_right (-v) (neg_pos.mpr ht)

/-- Two nonzero vectors are parallel if one is a multiple of the
other. -/
@[book "def:parallel-vectors"]
def Parallel (u v : V) : Prop := u ≠ 0 ∧ v ≠ 0 ∧ ∃ t : ℝ, v = t • u

/-- The rules for multiples. -/
@[book "prop:multiple-rules"]
theorem multiple_rules (s t : ℝ) (u v : V) :
    (s + t) • v = s • v + t • v ∧ s • (t • v) = (s * t) • v ∧
      t • (u + v) = t • u + t • v ∧ (1 : ℝ) • v = v ∧ (-1 : ℝ) • v = -v ∧ (0 : ℝ) • v = 0 :=
  ⟨add_smul s t v, smul_smul s t v, smul_add t u v, one_smul ℝ v, neg_one_smul ℝ v,
    zero_smul ℝ v⟩

/-- For `A ≠ B`, a point `C` lies on the line `AB` if and only if
`AC = t AB` for some `t`, and this `t` is unique. -/
@[book "prop:collinear-points"]
theorem collinear_points {A B : P} (hAB : A ≠ B) (C : P) :
    C ∈ line[ℝ, A, B] ↔ ∃! t : ℝ, (C -ᵥ A : V) = t • (B -ᵥ A) := by
  have hne : (B -ᵥ A : V) ≠ 0 := vsub_ne_zero.mpr hAB.symm
  constructor
  · intro hC
    obtain ⟨t, ht⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq (k := ℝ)).mp hC
    refine ⟨t, ?_, fun s hs => ?_⟩
    · rw [← ht, AffineMap.lineMap_apply, vadd_vsub]
    · rw [← ht, AffineMap.lineMap_apply, vadd_vsub] at hs
      exact smul_left_injective ℝ hne hs.symm
  · rintro ⟨t, ht, -⟩
    refine (mem_affineSpan_pair_iff_exists_lineMap_eq (k := ℝ)).mpr ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply, ← ht, vsub_vadd]

/-- In a plane, two nonzero vectors that are not parallel give each
vector as `a u + b v` with unique `a` and `b`. -/
@[book "thm:two-directions"]
theorem two_directions [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 2) {u v : V}
    (hu : u ≠ 0) (hnp : ∀ t : ℝ, v ≠ t • u) (w : V) :
    ∃! p : ℝ × ℝ, w = p.1 • u + p.2 • v := by
  have hli : LinearIndependent ℝ ![u, v] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      simp only [zero_smul, add_zero] at hst
      exact ⟨(smul_eq_zero.mp hst).resolve_right hu, rfl⟩
    · exfalso
      apply hnp (-(s / t))
      have : t • v = -(s • u) := eq_neg_of_add_eq_zero_right hst
      calc v = t⁻¹ • (t • v) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        _ = -(s / t) • u := by rw [this, smul_neg, smul_smul, neg_smul, div_eq_inv_mul]
  have hspan : Submodule.span ℝ (Set.range ![u, v]) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp [hdim])
  have hw : w ∈ Submodule.span ℝ {u, v} := by
    rw [← Matrix.range_cons_cons_empty, hspan]
    exact Submodule.mem_top
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hw
  refine ⟨(a, b), hab.symm, fun ⟨a', b'⟩ h => ?_⟩
  have h0 : (a' - a) • u + (b' - b) • v = 0 := by
    rw [sub_smul, sub_smul]
    have : a' • u + b' • v = a • u + b • v := h.symm.trans hab.symm
    rw [sub_add_sub_comm, this, sub_self]
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp hli _ _ h0
  simp only [Prod.mk.injEq]
  exact ⟨sub_eq_zero.mp h1, sub_eq_zero.mp h2⟩

/-- `OM = (OA + OB) / 2` for the midpoint `M` of `AB`. -/
@[book "prop:midpoint-vector"]
theorem midpoint_vector (O A B : P) :
    (midpoint ℝ A B -ᵥ O : V) = (1 / 2 : ℝ) • ((A -ᵥ O) + (B -ᵥ O)) := by
  rw [midpoint_vsub, smul_add, invOf_eq_inv, one_div]

/-- The point `G` with `OG = (OA + OB + OC) / 3` lies two thirds of the
way from each vertex to the midpoint of the opposite side. -/
@[book "thm:medians-meet"]
theorem medians_meet (O A B C G : P)
    (hG : (G -ᵥ O : V) = (1 / 3 : ℝ) • ((A -ᵥ O) + (B -ᵥ O) + (C -ᵥ O))) :
    (G -ᵥ A : V) = (2 / 3 : ℝ) • (midpoint ℝ B C -ᵥ A) ∧
      (G -ᵥ B : V) = (2 / 3 : ℝ) • (midpoint ℝ C A -ᵥ B) ∧
      (G -ᵥ C : V) = (2 / 3 : ℝ) • (midpoint ℝ A B -ᵥ C) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [← vsub_sub_vsub_cancel_right G _ O, ← vsub_sub_vsub_cancel_right (midpoint ℝ _ _) _ O,
      hG, midpoint_vector]
    module

end Math3.S23
