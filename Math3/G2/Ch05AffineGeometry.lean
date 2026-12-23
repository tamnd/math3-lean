/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Radon
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Math3.Core

/-!
# G2 Chapter 5: Affine geometry

The statements of Chapter 5 of G2 Classical Geometry. An affine space over a field `F` is a type
`P` of points with an `AddTorsor V P` for a vector space `V` over `F`, so `P - O` is `P -ᵥ O`
and `O + v` is `v +ᵥ O`. A list of `k` points is a map `Fin k → P`. The results on convex sets
are stated in a real vector space `E` of finite dimension `n = finrank ℝ E`, and the centroid and
Varignon results in the vector space `V` itself, with the midpoints given by `2 • K = A + B`.

Not stated: the lines and planes of an affine plane and of a space of dimension 3
(`cor:afg-lines-planes`), the affine maps given on a basis (`thm:afg-maps-basis`), the affine
group as a semidirect product (`prop:afg-semidirect`), the fundamental theorem of affine geometry
(`thm:afg-fundamental`), the determinant test for collinear points (`lem:afg-collinear-det`), and
the theorems of Ceva and Menelaus (`thm:afg-ceva`, `thm:afg-menelaus`). They need the case
analysis of the dimension count, the matrix form of `AGL_n(F)`, the proof that a map that keeps
lines keeps the ratios, and the cevians and transversals of a triangle, and they are left for a
later pass.
-/

namespace Math3.G2

open Module

/-! ### Affine spaces -/

/-- The three conditions of an affine space: `P + 0 = P`, `(P + u) + v = P + (u + v)`, and for
any two points `P`, `Q` exactly one vector `v` with `P + v = Q`. -/
@[book "def:afg-affine-space"]
structure AffSpaceAxioms (V P : Type*) [AddCommGroup V] [VAdd V P] : Prop where
  zero_vadd : ∀ p : P, (0 : V) +ᵥ p = p
  vadd_vadd : ∀ (p : P) (u v : V), v +ᵥ (u +ᵥ p) = (u + v) +ᵥ p
  unique : ∀ p q : P, ∃! v : V, v +ᵥ p = q

variable (F : Type*) {V P V' P' : Type*} [Field F] [AddCommGroup V] [Module F V] [AddTorsor V P]
  [AddCommGroup V'] [Module F V'] [AddTorsor V' P']

variable (V P) in
/-- An `AddTorsor V P` satisfies the three conditions. -/
theorem affSpaceAxioms : AffSpaceAxioms V P :=
  ⟨fun p => zero_vadd V p, fun _ _ _ => by rw [vadd_vadd, add_comm],
    fun p q => ⟨q -ᵥ p, vsub_vadd q p, fun _ hv => by rw [← hv, vadd_vsub]⟩⟩

/-! ### Affine combinations and barycentric coordinates -/

/-- The affine combination `λ₁ P₁ + ⋯ + λₖ Pₖ` of a list of points, for weights with sum `1`. It
is the point `O + ∑ λᵢ (Pᵢ - O)` for any point `O`, by `affComb_origin`. -/
@[book "def:afg-affine-combination"]
noncomputable def affComb {k : ℕ} (p : Fin k → P) (w : Fin k → F) : P :=
  Finset.univ.affineCombination F p w

variable {F}

/-- An affine combination does not depend on the origin `O`, and a combination with the weight
sum `0` is a vector that does not depend on `O`. -/
@[book "prop:afg-combination-origin"]
theorem affComb_origin {k : ℕ} (p : Fin k → P) (w : Fin k → F) :
    ((∑ i, w i = 1) → ∀ O : P, affComb F p w = (∑ i, w i • (p i -ᵥ O)) +ᵥ O) ∧
      ((∑ i, w i = 0) → ∀ O O' : P, ∑ i, w i • (p i -ᵥ O) = ∑ i, w i • (p i -ᵥ O')) := by
  refine ⟨fun h O => ?_, fun h O O' => ?_⟩
  · rw [affComb, Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ w p h O,
      Finset.weightedVSubOfPoint_apply]
  · have e := Finset.univ.weightedVSubOfPoint_eq_of_sum_eq_zero w p h O O'
    simpa only [Finset.weightedVSubOfPoint_apply] using e

theorem affComb_eq_vadd {k : ℕ} (p : Fin k → P) (w : Fin k → F) (h : ∑ i, w i = 1) (O : P) :
    affComb F p w = (∑ i, w i • (p i -ᵥ O)) +ᵥ O :=
  (affComb_origin p w).1 h O

/-- Each point is an affine combination of an affine basis for exactly one list of weights with
the sum `1`. -/
@[book "thm:afg-barycentric-unique"]
theorem barycentric_unique {ι : Type*} [Fintype ι] (b : AffineBasis ι F P) (X : P) :
    ∃! w : ι → F, ∑ i, w i = 1 ∧ Finset.univ.affineCombination F b w = X := by
  refine ⟨fun i => b.coord i X,
    ⟨b.sum_coord_apply_eq_one X, b.affineCombination_coord_eq_self X⟩, ?_⟩
  rintro w ⟨hw, rfl⟩
  funext i
  exact (b.coord_apply_combination_of_mem (Finset.mem_univ i) hw).symm

/-- The barycentric coordinates of a point `X` with respect to an affine basis. -/
@[book "def:afg-barycentric"]
noncomputable def barycentric {ι : Type*} (b : AffineBasis ι F P) (X : P) : ι → F :=
  fun i => b.coord i X

/-! ### Affine subspaces -/

variable (F) in
/-- A set `S` is an affine subspace if it is `P + W = {P + w : w ∈ W}` for a point `P` and a
subspace `W`. -/
@[book "def:afg-affine-subspace"]
def IsAffSubspace (S : Set P) : Prop :=
  ∃ (p : P) (W : Submodule F V), S = {x | ∃ w ∈ W, x = w +ᵥ p}

/-- A nonempty set of points is an affine subspace exactly when it contains each affine
combination of each finite list of its points. -/
@[book "prop:afg-subspace-combinations"]
theorem isAffSubspace_iff {S : Set P} (hne : S.Nonempty) :
    IsAffSubspace F S ↔ ∀ (k : ℕ) (p : Fin k → P) (w : Fin k → F),
      (∀ i, p i ∈ S) → ∑ i, w i = 1 → affComb F p w ∈ S := by
  constructor
  · rintro ⟨p0, W, rfl⟩ k p w hp hw
    have hS : ∀ x : P, x ∈ AffineSubspace.mk' p0 W ↔ ∃ v ∈ W, x = v +ᵥ p0 := fun x => by
      rw [AffineSubspace.mem_mk']
      exact ⟨fun h => ⟨_, h, (vsub_vadd x p0).symm⟩, fun ⟨v, hv, hx⟩ => by rwa [hx, vadd_vsub]⟩
    have hle : affineSpan F (Set.range p) ≤ AffineSubspace.mk' p0 W := by
      rw [affineSpan_le]
      rintro _ ⟨i, rfl⟩
      exact (hS _).2 (hp i)
    exact (hS _).1 (hle (affineCombination_mem_affineSpan hw p))
  · intro hc
    obtain ⟨p0, hp0⟩ := hne
    have key : ∀ (k : ℕ) (q : Fin k → P) (w : Fin k → F), (∀ i, q i ∈ S) → ∑ i, w i = 1 →
        (∑ i, w i • (q i -ᵥ p0)) +ᵥ p0 ∈ S := fun k q w hq hw => by
      rw [← affComb_eq_vadd q w hw p0]
      exact hc k q w hq hw
    let W : Submodule F V :=
      { carrier := {v | v +ᵥ p0 ∈ S}
        add_mem' := fun {u v} hu hv => by
          have hu' : u +ᵥ p0 ∈ S := hu
          have hv' : v +ᵥ p0 ∈ S := hv
          have h := key 3 ![u +ᵥ p0, v +ᵥ p0, p0] ![1, 1, -1]
            (by simp [Fin.forall_fin_succ, hu', hv', hp0]) (by norm_num [Fin.sum_univ_three])
          change (u + v) +ᵥ p0 ∈ S
          simpa [Fin.sum_univ_three] using h
        zero_mem' := by simpa using hp0
        smul_mem' := fun c v hv => by
          have hv' : v +ᵥ p0 ∈ S := hv
          have h := key 2 ![v +ᵥ p0, p0] ![c, 1 - c]
            (by simp [Fin.forall_fin_succ, hv', hp0]) (by simp [Fin.sum_univ_two])
          change c • v +ᵥ p0 ∈ S
          simpa [Fin.sum_univ_two] using h }
    refine ⟨p0, W, Set.ext fun x => ⟨fun hx => ⟨x -ᵥ p0, ?_, (vsub_vadd x p0).symm⟩, ?_⟩⟩
    · change (x -ᵥ p0) +ᵥ p0 ∈ S
      rwa [vsub_vadd]
    · rintro ⟨v, hv, rfl⟩
      exact hv

/-- Two affine subspaces are parallel if the direction of one of them is in the direction of the
other. -/
@[book "def:afg-parallel"]
def AffParallel (S T : AffineSubspace F P) : Prop :=
  S.direction ≤ T.direction ∨ T.direction ≤ S.direction

variable (F) in
/-- The affine span of a set `X`: the intersection of all affine subspaces that contain `X`. -/
@[book "def:afg-span"]
def affSpan (X : Set P) : AffineSubspace F P :=
  sInf {S : AffineSubspace F P | X ⊆ S}

/-- The affine span is Mathlib's `affineSpan`. -/
theorem affSpan_eq (X : Set P) : affSpan F X = affineSpan F X :=
  le_antisymm (sInf_le (subset_affineSpan F X)) (le_sInf fun _ h => affineSpan_le.2 h)

variable (F) in
/-- The points `P₀, …, Pₖ` are affinely independent if the vectors `P₁ - P₀, …, Pₖ - P₀` are
linearly independent. -/
@[book "def:afg-affine-independent"]
def AffIndep {k : ℕ} (p : Fin (k + 1) → P) : Prop :=
  LinearIndependent F fun i : Fin k => p i.succ -ᵥ p 0

variable (F) in
/-- An affine basis: a list of affinely independent points whose affine span is the whole space.
-/
def AffBasis {k : ℕ} (p : Fin (k + 1) → P) : Prop :=
  AffIndep F p ∧ affSpan F (Set.range p) = ⊤

/-- The dimension of the join `S ∨ T` of two nonempty affine subspaces with the directions `W` and
`U` is `dim (W + U)` if they meet and `dim (W + U) + 1` if they do not meet. -/
@[book "thm:afg-join-dimension"]
theorem join_dimension [FiniteDimensional F V] (S T : AffineSubspace F P)
    (hS : (S : Set P).Nonempty) (hT : (T : Set P).Nonempty) :
    (((S : Set P) ∩ T).Nonempty →
        finrank F (S ⊔ T).direction = finrank F ↥(S.direction ⊔ T.direction)) ∧
      ((S : Set P) ∩ T = ∅ →
        finrank F (S ⊔ T).direction = finrank F ↥(S.direction ⊔ T.direction) + 1) := by
  refine ⟨fun ⟨p, hpS, hpT⟩ => ?_, fun hST => ?_⟩
  · rw [AffineSubspace.direction_sup hpS hpT, vsub_self, Submodule.span_singleton_eq_bot.2 rfl,
      sup_bot_eq]
  · obtain ⟨p₁, hp₁⟩ := hS
    obtain ⟨p₂, hp₂⟩ := hT
    have hv : p₂ -ᵥ p₁ ∉ S.direction ⊔ T.direction := by
      intro hmem
      obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hmem
      have h1 : y +ᵥ p₁ ∈ S := AffineSubspace.vadd_mem_of_mem_direction hy hp₁
      have h2 : -z +ᵥ p₂ ∈ T :=
        AffineSubspace.vadd_mem_of_mem_direction (T.direction.neg_mem hz) hp₂
      have h3 : -z +ᵥ p₂ = y +ᵥ p₁ := by
        rw [← vsub_vadd p₂ p₁, ← hyz, vadd_vadd]
        congr 1
        abel
      have hm : y +ᵥ p₁ ∈ (S : Set P) ∩ T := ⟨h1, h3 ▸ h2⟩
      rw [hST] at hm
      exact hm
    have hv0 : p₂ -ᵥ p₁ ≠ 0 := fun h0 => hv (by rw [h0]; exact Submodule.zero_mem _)
    have hd := (Submodule.disjoint_span_singleton' hv0).2 hv
    have e := Submodule.finrank_sup_add_finrank_inf_eq (S.direction ⊔ T.direction)
      (F ∙ (p₂ -ᵥ p₁))
    rw [disjoint_iff.1 hd, finrank_bot, finrank_span_singleton hv0] at e
    rw [AffineSubspace.direction_sup hp₁ hp₂]
    omega

/-! ### Affine maps -/

variable (F) in
/-- A map `f` is affine if there is a linear map `L` with `f (P + v) = f P + L v`. -/
@[book "def:afg-affine-map"]
def IsAffMap (f : P → P') : Prop :=
  ∃ L : V →ₗ[F] V', ∀ (p : P) (v : V), f (v +ᵥ p) = L v +ᵥ f p

/-- A map is affine exactly when it keeps the affine combinations. -/
@[book "prop:afg-map-combinations"]
theorem isAffMap_iff (f : P → P') :
    IsAffMap F f ↔ ∀ (k : ℕ) (p : Fin k → P) (w : Fin k → F), ∑ i, w i = 1 →
      f (affComb F p w) = affComb F (f ∘ p) w := by
  constructor
  · rintro ⟨L, hL⟩ k p w hw
    obtain ⟨O⟩ : Nonempty P := inferInstance
    have hp : ∀ i, f (p i) = L (p i -ᵥ O) +ᵥ f O := fun i => by rw [← hL, vsub_vadd]
    rw [affComb_eq_vadd p w hw O, affComb_eq_vadd _ w hw (f O), hL, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Function.comp_apply, hp i, vadd_vsub]
  · intro hc
    obtain ⟨O⟩ : Nonempty P := inferInstance
    have h3 : ∀ a b c : P,
        f (((a -ᵥ c) + (b -ᵥ c)) +ᵥ c) = ((f a -ᵥ f c) + (f b -ᵥ f c)) +ᵥ f c := by
      intro a b c
      have hw : ∑ i, (![1, 1, -1] : Fin 3 → F) i = 1 := by norm_num [Fin.sum_univ_three]
      have e := hc 3 ![a, b, c] ![1, 1, -1] hw
      rw [affComb_eq_vadd _ _ hw c, affComb_eq_vadd _ _ hw (f c)] at e
      simpa [Fin.sum_univ_three] using e
    have h2 : ∀ (t : F) (a c : P), f (t • (a -ᵥ c) +ᵥ c) = t • (f a -ᵥ f c) +ᵥ f c := by
      intro t a c
      have hw : ∑ i, (![t, 1 - t] : Fin 2 → F) i = 1 := by simp [Fin.sum_univ_two]
      have e := hc 2 ![a, c] ![t, 1 - t] hw
      rw [affComb_eq_vadd _ _ hw c, affComb_eq_vadd _ _ hw (f c)] at e
      simpa [Fin.sum_univ_two] using e
    let L : V →ₗ[F] V' :=
      { toFun := fun v => f (v +ᵥ O) -ᵥ f O
        map_add' := fun u v => by
          have e := h3 (u +ᵥ O) (v +ᵥ O) O
          simp only [vadd_vsub] at e
          rw [e, vadd_vsub]
        map_smul' := fun t v => by
          have e := h2 t (v +ᵥ O) O
          simp only [vadd_vsub] at e
          rw [e, vadd_vsub, RingHom.id_apply] }
    refine ⟨L, fun p v => ?_⟩
    have e := h3 (v +ᵥ O) p O
    rw [vadd_vsub, ← vadd_vadd, vsub_vadd, ← vadd_vadd, vsub_vadd] at e
    exact e

variable (F P) in
/-- The affine group: the group of the affine bijections of `P`. -/
@[book "def:afg-affine-group"]
abbrev AffGroup : Type _ := P ≃ᵃ[F] P

variable (F) in
/-- `t` is the ratio `CD / AB` of parallel segments: `A ≠ B` and `D - C = t (B - A)`. -/
@[book "def:afg-ratio"]
def IsRatio (A B C D : P) (t : F) : Prop :=
  A ≠ B ∧ D -ᵥ C = t • (B -ᵥ A)

/-- An affine map keeps the ratios of parallel segments. -/
@[book "prop:afg-ratio-kept"]
theorem isRatio_map (f : P →ᵃ[F] P') {A B C D : P} {t : F} (hf : f A ≠ f B)
    (h : IsRatio F A B C D t) : IsRatio F (f A) (f B) (f C) (f D) t :=
  ⟨hf, by rw [← f.linear_apply_vsub, ← f.linear_apply_vsub, h.2, map_smul]⟩

/-- The only automorphism of the field `ℝ` is the identity. -/
@[book "lem:afg-real-automorphism"]
theorem real_ringEquiv_eq_refl (σ : ℝ ≃+* ℝ) : σ = RingEquiv.refl ℝ := by
  ext x
  simp

/-! ### Centroid and Varignon -/

/-- The medians of a triangle `ABC` meet at the centroid `G` with `3 G = A + B + C`: if `K`, `L`,
`M` are the midpoints of `BC`, `CA`, `AB`, then `G - A = 2 (K - G)`, and so on, so `AG / GK = 2`.
-/
@[book "prop:afg-centroid"]
theorem centroid_medians {A B C G K L M : V} (hG : (3 : F) • G = A + B + C)
    (hK : (2 : F) • K = B + C) (hL : (2 : F) • L = C + A) (hM : (2 : F) • M = A + B) :
    G - A = (2 : F) • (K - G) ∧ G - B = (2 : F) • (L - G) ∧ G - C = (2 : F) • (M - G) :=
  ⟨by linear_combination (norm := module) hG - hK, by linear_combination (norm := module) hG - hL,
    by linear_combination (norm := module) hG - hM⟩

/-- Varignon: the midpoints `K`, `L`, `M`, `N` of `AB`, `BC`, `CD`, `DA` satisfy
`L - K = M - N = (C - A) / 2`. -/
@[book "prop:afg-varignon"]
theorem varignon (h2 : (2 : F) ≠ 0) {A B C D K L M N : V} (hK : (2 : F) • K = A + B)
    (hL : (2 : F) • L = B + C) (hM : (2 : F) • M = C + D) (hN : (2 : F) • N = D + A) :
    L - K = M - N ∧ (2 : F) • (L - K) = C - A := by
  have e1 : (2 : F) • (L - K) = C - A := by linear_combination (norm := module) hL - hK
  have e2 : (2 : F) • (M - N) = C - A := by linear_combination (norm := module) hM - hN
  exact ⟨smul_right_injective V h2 (e1.trans e2.symm), e1⟩

/-! ### Convex sets -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A convex set contains each convex combination of its points. -/
@[book "prop:afg-convex-combinations"]
theorem convex_combination_mem {C : Set E} (hC : Convex ℝ C) {ι : Type*} (t : Finset ι)
    (w : ι → ℝ) (z : ι → E) (h0 : ∀ i ∈ t, 0 ≤ w i) (h1 : ∑ i ∈ t, w i = 1)
    (hz : ∀ i ∈ t, z i ∈ C) : ∑ i ∈ t, w i • z i ∈ C :=
  hC.sum_mem h0 h1 hz

/-- The convex hull of `X`: the intersection of all convex sets that contain `X`. -/
@[book "def:afg-convex-hull"]
def convHull (X : Set E) : Set E :=
  ⋂₀ {C | Convex ℝ C ∧ X ⊆ C}

/-- The convex hull is Mathlib's `convexHull`. -/
theorem convHull_eq (X : Set E) : convHull X = convexHull ℝ X := by
  ext x
  rw [mem_convexHull_iff]
  simp only [convHull, Set.mem_sInter, Set.mem_ofPred_eq, and_imp]
  exact ⟨fun h t hs hc => h t hc hs, fun h t hc hs => h t hs hc⟩

/-- Carathéodory: each point of the convex hull of `X` is in the convex hull of at most `n + 1`
points of `X`. -/
@[book "thm:afg-caratheodory"]
theorem caratheodory [FiniteDimensional ℝ E] {X : Set E} {x : E} (hx : x ∈ convexHull ℝ X) :
    ∃ t : Finset E, (t : Set E) ⊆ X ∧ t.card ≤ finrank ℝ E + 1 ∧
      x ∈ convexHull ℝ (t : Set E) := by
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion] at hx
  obtain ⟨t, hts, hai, hxt⟩ := hx
  refine ⟨t, hts, ?_, hxt⟩
  have h := hai.card_le_finrank_succ
  have h' := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → E)))
  rw [Fintype.card_coe] at h
  omega

/-- Radon: each list of `n + 2` points can be split into two parts whose convex hulls meet. -/
@[book "thm:afg-radon"]
theorem radon [FiniteDimensional ℝ E] (f : Fin (finrank ℝ E + 2) → E) :
    ∃ I : Set (Fin (finrank ℝ E + 2)),
      (convexHull ℝ (f '' I) ∩ convexHull ℝ (f '' Iᶜ)).Nonempty := by
  apply Convex.radon_partition
  intro h
  have h1 := h.card_le_finrank_succ
  have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range f))
  rw [Fintype.card_fin] at h1
  omega

/-- Helly: if each `n + 1` of the convex sets `C i`, `i ∈ s`, have a common point and there are at
least `n + 1` of them, then all of them have a common point. -/
@[book "thm:afg-helly"]
theorem helly [FiniteDimensional ℝ E] {ι : Type*} {C : ι → Set E} {s : Finset ι}
    (h_card : finrank ℝ E + 1 ≤ s.card) (h_convex : ∀ i ∈ s, Convex ℝ (C i))
    (h_inter : ∀ I ⊆ s, I.card = finrank ℝ E + 1 → (⋂ i ∈ I, C i).Nonempty) :
    (⋂ i ∈ s, C i).Nonempty :=
  Convex.helly_theorem h_card h_convex h_inter

end Math3.G2
