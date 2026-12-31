/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch06SturmLine
import Mathlib.Algebra.Ring.Subring.Order
import Mathlib.FieldTheory.Isaacs
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# F8 Chapter 6: the real closure

* `RcfmIsRealClosure K R`: the ordered field `R` is a real closure of the ordered field `K`.
* Existence. In an algebraic closure `C` of `K` we take a maximal field `E` between `K` and `C` such
  that `-1` is no sum of terms `a b²` with `a ≥ 0` in `K` and `b` in `E`. The field `E` contains the
  square roots of the elements `a ≥ 0` of `K`, `rcfm_sqrt_mem`, and it is real closed,
  `rcfm_maximal_realClosed`.
* Uniqueness. A homomorphism between two real closures over `K` exists since the numbers of roots
  agree, `rcfm_closure_hom`. It is onto. Two isomorphisms over `K` are equal, `rcfm_closure_auto`.
* The algebraic part of a real closed field, `rcfm_algebraic_part`.
-/

namespace Math3.F8

open Polynomial

universe u v w

/-- **Real closure.** "Let `(K, <)` be an ordered field. A **real closure** of `(K, <)` is a real
closed field `R ⊇ K` that is algebraic over `K` and whose order extends the order of `K`."

In Lean: `K ⊆ R` is an algebra structure, and the last condition says that the map from `K` to `R`
preserves `<`. -/
@[book "def:rcfm-real-closure"]
structure RcfmIsRealClosure (K : Type u) (R : Type v) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra K R] :
    Prop where
  realClosed : RcfmRealClosed R
  isAlgebraic : Algebra.IsAlgebraic K R
  strictMono : StrictMono (algebraMap K R)

/-! ### Weighted sums of squares -/

section Weighted

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {C : Type v} [Field C] [Algebra K C]

/-- The sums of terms `a b²` with `a ≥ 0` in `K` and `b` in `E`. -/
def rcfmWeighted (E : IntermediateField K C) : AddSubmonoid C :=
  AddSubmonoid.closure {x | ∃ a : K, 0 ≤ a ∧ ∃ b ∈ E, x = algebraMap K C a * (b * b)}

omit [IsStrictOrderedRing K] in
theorem rcfm_weighted_mem {E : IntermediateField K C} {a : K} (ha : 0 ≤ a) {b : C} (hb : b ∈ E) :
    algebraMap K C a * (b * b) ∈ rcfmWeighted E :=
  AddSubmonoid.subset_closure ⟨a, ha, b, hb, rfl⟩

omit [IsStrictOrderedRing K] in
theorem rcfm_weighted_mono {E F : IntermediateField K C} (h : E ≤ F) :
    rcfmWeighted E ≤ rcfmWeighted F :=
  AddSubmonoid.closure_mono fun _ ⟨a, ha, b, hb, hx⟩ => ⟨a, ha, b, h hb, hx⟩

theorem rcfm_weighted_bot {x : C} (hx : x ∈ rcfmWeighted (⊥ : IntermediateField K C)) :
    ∃ a : K, 0 ≤ a ∧ x = algebraMap K C a := by
  induction hx using AddSubmonoid.closure_induction with
  | mem x h =>
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hb
    exact ⟨a * (c * c), mul_nonneg ha (mul_self_nonneg c), by rw [map_mul, map_mul]⟩
  | zero => exact ⟨0, le_rfl, (map_zero _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, add_nonneg ha hb, (map_add _ a b).symm⟩

/-- The field `E` is allowed if `-1` is no weighted sum of squares. -/
def RcfmAllowed (E : IntermediateField K C) : Prop := (-1 : C) ∉ rcfmWeighted E

theorem rcfm_allowed_bot : RcfmAllowed (⊥ : IntermediateField K C) := by
  intro h
  obtain ⟨a, ha, h1⟩ := rcfm_weighted_bot h
  have h2 : (-1 : K) = a := (algebraMap K C).injective (by rw [← h1, map_neg, map_one])
  linarith

omit [IsStrictOrderedRing K] in
/-- The union of a chain of allowed fields is allowed. -/
theorem rcfm_allowed_chain {c : Set (IntermediateField K C)} (hc : IsChain (· ≤ ·) c)
    (hne : c.Nonempty) (h : ∀ E ∈ c, RcfmAllowed E) :
    RcfmAllowed (⨆ E : c, (E : IntermediateField K C)) := by
  have : Nonempty c := hne.to_subtype
  have hd : Directed (· ≤ ·) fun E : c => (E : IntermediateField K C) := by
    intro E F
    rcases hc.total E.2 F.2 with h1 | h1
    · exact ⟨F, h1, le_rfl⟩
    · exact ⟨E, le_rfl, h1⟩
  have h1 : ∀ x ∈ rcfmWeighted (⨆ E : c, (E : IntermediateField K C)),
      ∃ E : c, x ∈ rcfmWeighted (E : IntermediateField K C) := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x h =>
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      have h2 : b ∈ ((⨆ E : c, (E : IntermediateField K C) : IntermediateField K C) : Set C) := hb
      rw [IntermediateField.coe_iSup_of_directed hd] at h2
      obtain ⟨E, hE⟩ := Set.mem_iUnion.1 h2
      exact ⟨E, rcfm_weighted_mem ha hE⟩
    | zero => exact ⟨Classical.arbitrary c, zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨E, hE⟩ := hx
      obtain ⟨F, hF⟩ := hy
      obtain ⟨G, h2, h3⟩ := hd E F
      exact ⟨G, add_mem (rcfm_weighted_mono h2 hE) (rcfm_weighted_mono h3 hF)⟩
  intro h2
  obtain ⟨E, hE⟩ := h1 _ h2
  exact h E E.2 hE

/-- The field of the elements `u + v s` with `u, v` in `E`, for a square root `s` of an element of
`E` that is not in `E`. -/
def rcfmAdjoinSqrt (E : IntermediateField K C) (s a : C) (ha : a ∈ E) (hs : s * s = a)
    (hsE : s ∉ E) : IntermediateField K C where
  carrier := {x | ∃ u ∈ E, ∃ v ∈ E, x = u + v * s}
  mul_mem' := by
    rintro _ _ ⟨u, hu, v, hv, rfl⟩ ⟨u', hu', v', hv', rfl⟩
    refine ⟨u * u' + v * v' * a, add_mem (mul_mem hu hu') (mul_mem (mul_mem hv hv') ha),
      u * v' + v * u', add_mem (mul_mem hu hv') (mul_mem hv hu'), ?_⟩
    rw [← hs]
    ring
  add_mem' := by
    rintro _ _ ⟨u, hu, v, hv, rfl⟩ ⟨u', hu', v', hv', rfl⟩
    exact ⟨u + u', add_mem hu hu', v + v', add_mem hv hv', by ring⟩
  algebraMap_mem' r := ⟨algebraMap K C r, E.algebraMap_mem r, 0, zero_mem E, by ring⟩
  inv_mem' := by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    by_cases h0 : u + v * s = 0
    · exact ⟨0, zero_mem E, 0, zero_mem E, by rw [h0, inv_zero, zero_mul, add_zero]⟩
    have hn : u * u - v * v * a ≠ 0 := by
      intro h1
      have h2 : (u - v * s) * (u + v * s) = 0 := by
        rw [← hs] at h1
        linear_combination h1
      have h3 : u = v * s := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right h0)
      by_cases hv0 : v = 0
      · rw [hv0, zero_mul] at h3
        exact h0 (by rw [h3, hv0, zero_mul, add_zero])
      · refine hsE ?_
        have h4 : s = u / v := by rw [h3, mul_div_cancel_left₀ _ hv0]
        rw [h4]
        exact div_mem hu hv
    have hnE : u * u - v * v * a ∈ E := sub_mem (mul_mem hu hu) (mul_mem (mul_mem hv hv) ha)
    refine ⟨u / (u * u - v * v * a), div_mem hu hnE, -v / (u * u - v * v * a),
      div_mem (neg_mem hv) hnE, inv_eq_of_mul_eq_one_right ?_⟩
    have h5 : (u + v * s) * (u / (u * u - v * v * a) + -v / (u * u - v * v * a) * s) =
        (u * u - v * v * (s * s)) / (u * u - v * v * a) := by ring
    rw [h5, hs, div_self hn]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem rcfm_le_adjoinSqrt {E : IntermediateField K C} {s a : C} (ha : a ∈ E) (hs : s * s = a)
    (hsE : s ∉ E) : E ≤ rcfmAdjoinSqrt E s a ha hs hsE :=
  fun x hx => ⟨x, hx, 0, zero_mem E, by rw [zero_mul, add_zero]⟩

/-- A maximal allowed field contains the square roots of the elements `a ≥ 0` of `K`. -/
theorem rcfm_sqrt_mem {E : IntermediateField K C}
    (hE : Maximal (· ∈ {E : IntermediateField K C | RcfmAllowed E}) E) {a : K} (ha : 0 ≤ a) {s : C}
    (hs : s * s = algebraMap K C a) : s ∈ E := by
  by_contra hsE
  have haE : algebraMap K C a ∈ E := E.algebraMap_mem a
  have h1 : ∀ x ∈ rcfmWeighted (rcfmAdjoinSqrt E s _ haE hs hsE),
      ∃ P ∈ rcfmWeighted E, ∃ Q ∈ E, x = P + Q * s := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x h =>
      obtain ⟨b, hb, _, ⟨y, hy, z, hz, rfl⟩, rfl⟩ := h
      refine ⟨algebraMap K C b * (y * y) + algebraMap K C (b * a) * (z * z),
        add_mem (rcfm_weighted_mem hb hy) (rcfm_weighted_mem (mul_nonneg hb ha) hz),
        algebraMap K C b * (y * z + z * y),
        mul_mem (E.algebraMap_mem b) (add_mem (mul_mem hy hz) (mul_mem hz hy)), ?_⟩
      rw [map_mul, ← hs]
      ring
    | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by rw [zero_mul, add_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨P, hP, Q, hQ, rfl⟩ := hx
      obtain ⟨P', hP', Q', hQ', rfl⟩ := hy
      exact ⟨P + P', add_mem hP hP', Q + Q', add_mem hQ hQ', by ring⟩
  have hPE : ∀ x ∈ rcfmWeighted E, x ∈ E := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x h =>
      obtain ⟨b, _, y, hy, rfl⟩ := h
      exact mul_mem (E.algebraMap_mem b) (mul_mem hy hy)
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
  have h2 : RcfmAllowed (rcfmAdjoinSqrt E s _ haE hs hsE) := by
    intro h3
    obtain ⟨P, hP, Q, hQ, h4⟩ := h1 _ h3
    by_cases hQ0 : Q = 0
    · rw [hQ0, zero_mul, add_zero] at h4
      exact hE.1 (show (-1 : C) ∈ rcfmWeighted E from h4 ▸ hP)
    · refine hsE ?_
      have h5 : s = (-1 - P) / Q := by
        rw [h4, add_sub_cancel_left, mul_div_cancel_left₀ _ hQ0]
      rw [h5]
      exact div_mem (sub_mem (neg_mem (one_mem E)) (hPE P hP)) hQ
  exact hsE (hE.2 h2 (rcfm_le_adjoinSqrt haE hs hsE) ⟨0, zero_mem E, 1, one_mem E, by ring⟩)

end Weighted

/-! ### Existence -/

section Existence

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {C : Type u} [Field C] [Algebra K C] [IsAlgClosed C]

theorem rcfm_sqrt_exists (E : IntermediateField K C)
    (hE : Maximal (· ∈ {E : IntermediateField K C | RcfmAllowed E}) E) {a : K} (ha : 0 ≤ a) :
    ∃ r : E, algebraMap K E a = r * r := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K C a) (n := 2) two_pos
  have hs' : s * s = algebraMap K C a := by rw [← sq, hs]
  exact ⟨⟨s, rcfm_sqrt_mem hE ha hs'⟩, Subtype.ext hs'.symm⟩

/-- A maximal allowed field is real closed. -/
theorem rcfm_maximal_realClosed (E : IntermediateField K C)
    (hE : Maximal (· ∈ {E : IntermediateField K C | RcfmAllowed E}) E) : RcfmRealClosed E := by
  constructor
  · intro h
    have h1 : ∀ x : E, IsSumSq x → (x : C) ∈ rcfmWeighted E := by
      intro x hx
      induction hx with
      | zero => exact zero_mem _
      | sq_add y _ ih =>
        have h2 := rcfm_weighted_mem (K := K) (E := E) zero_le_one y.2
        rw [map_one, one_mul] at h2
        exact add_mem h2 ih
    exact hE.1 (h1 _ h)
  · intro L _ _ _ hL
    let j : L →ₐ[E] C := IsAlgClosed.lift
    let F : IntermediateField K C := IntermediateField.restrictScalars K j.fieldRange
    have hEF : E ≤ F := fun x hx => ⟨algebraMap E L ⟨x, hx⟩, j.commutes ⟨x, hx⟩⟩
    have h1 : ∀ x ∈ rcfmWeighted F, ∃ t : L, IsSumSq t ∧ j t = x := by
      intro x hx
      induction hx using AddSubmonoid.closure_induction with
      | mem x h =>
        obtain ⟨a, ha, _, ⟨l, rfl⟩, rfl⟩ := h
        obtain ⟨r, hr⟩ := rcfm_sqrt_exists E hE ha
        refine ⟨(algebraMap E L r * l) * (algebraMap E L r * l), IsSumSq.mul_self _, ?_⟩
        have h2 : algebraMap K C a = (r : C) * r := congrArg Subtype.val hr
        have h3 : j (algebraMap E L r) = (r : C) := j.commutes r
        change j _ = algebraMap K C a * (j l * j l)
        rw [map_mul, map_mul, h3, h2]
        ring
      | zero => exact ⟨0, IsSumSq.zero, map_zero j⟩
      | add x y _ _ hx hy =>
        obtain ⟨t, ht, rfl⟩ := hx
        obtain ⟨t', ht', rfl⟩ := hy
        exact ⟨t + t', ht.add ht', map_add j t t'⟩
    have h2 : RcfmAllowed F := by
      intro h3
      obtain ⟨t, ht, h4⟩ := h1 _ h3
      have h5 : t = -1 := j.toRingHom.injective (by
        change j t = j (-1)
        rw [h4, map_neg, map_one])
      exact hL (h5 ▸ ht)
    intro l
    have h3 : j l ∈ E := hE.2 h2 hEF ⟨l, rfl⟩
    exact ⟨⟨j l, h3⟩, j.toRingHom.injective (j.commutes ⟨j l, h3⟩)⟩

end Existence

/-- An ordered field has a real closure in its own universe. -/
theorem rcfm_exists_closure (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∃ (R : Type u) (_ : Field R) (_ : LinearOrder R) (_ : IsStrictOrderedRing R) (_ : Algebra K R),
      RcfmIsRealClosure K R := by
  obtain ⟨E, _, hE⟩ := zorn_le_nonempty₀
    {E : IntermediateField K (AlgebraicClosure K) | RcfmAllowed E}
    (fun c hc hch E hE => ⟨⨆ E : c, (E : IntermediateField K (AlgebraicClosure K)),
      rcfm_allowed_chain hch ⟨E, hE⟩ fun F hF => hc hF,
      fun F hF => le_iSup (fun E : c => (E : IntermediateField K (AlgebraicClosure K))) ⟨F, hF⟩⟩)
    ⊥ rcfm_allowed_bot
  have h1 := rcfm_maximal_realClosed E hE
  obtain ⟨o, ho⟩ := (rcfm_orderable E).2 h1.1
  refine ⟨E, inferInstance, o, ho, inferInstance, h1, ⟨fun x => ?_⟩, ?_⟩
  · exact (isAlgebraic_algebraMap_iff (algebraMap E (AlgebraicClosure K)).injective).1
      (Algebra.IsAlgebraic.isAlgebraic (x : AlgebraicClosure K))
  · intro x y hxy
    obtain ⟨r, hr⟩ := rcfm_sqrt_exists E hE (sub_nonneg.2 hxy.le)
    refine lt_of_le_of_ne ?_ fun h => hxy.ne ((algebraMap K E).injective h)
    rw [← sub_nonneg, ← map_sub, hr]
    exact mul_self_nonneg r

/-! ### Uniqueness -/

section Uniqueness

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra K R]
variable {R' : Type w} [Field R'] [LinearOrder R'] [IsStrictOrderedRing R'] [Algebra K R']

omit [IsStrictOrderedRing K] in
/-- An ordered field that is algebraic over `K` and extends its order has a homomorphism over `K`
to each real closed field that extends the order, if it is real closed itself. -/
theorem rcfm_closure_hom [IsRealClosed R] [IsRealClosed R'] [Algebra.IsAlgebraic K R]
    (h : StrictMono (algebraMap K R)) (h' : StrictMono (algebraMap K R')) :
    Nonempty (R →ₐ[K] R') := by
  refine Field.nonempty_algHom_of_exists_root fun x => ?_
  have hx : IsIntegral K x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have h1 : 1 ≤ (minpoly K x).natDegree := minpoly.natDegree_pos hx
  have h2 := (rcfm_sturm_line (R := R)).2 K R' (algebraMap K R) (algebraMap K R') h h'
    (minpoly K x) h1
  have h3 : {r : R | (minpoly K x).eval₂ (algebraMap K R) r = 0}.Finite := by
    have h4 : ((minpoly K x).map (algebraMap K R)) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap K R).injective).2 (minpoly.ne_zero hx)
    refine (((minpoly K x).map (algebraMap K R)).roots.toFinset.finite_toSet).subset ?_
    intro r hr
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots h4, IsRoot.def, eval_map]
    exact hr
  have h5 : {r : R | (minpoly K x).eval₂ (algebraMap K R) r = 0}.ncard ≠ 0 :=
    Set.ncard_ne_zero_of_mem (minpoly.aeval K x) h3
  rw [h2.2] at h5
  obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero h5
  exact ⟨y, hy⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [LinearOrder R] [IsStrictOrderedRing R]
  [LinearOrder R'] [IsStrictOrderedRing R'] in
/-- A homomorphism over `K` to an algebraic extension that is formally real is onto. -/
theorem rcfm_closure_surjective [IsRealClosed R] [IsRealClosed R'] [Algebra.IsAlgebraic K R']
    (φ : R →ₐ[K] R') : Function.Surjective φ := by
  let i : Algebra R R' := φ.toRingHom.toAlgebra
  have t : IsScalarTower K R R' := IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have a : Algebra.IsAlgebraic R R' := Algebra.IsAlgebraic.tower_top (K := K) R
  exact rcfm_surjective_of_formallyReal (R := R) R' rcfm_formallyReal

omit [LinearOrder K] [IsStrictOrderedRing K] [IsStrictOrderedRing R] in
/-- An automorphism over `K` that preserves the order of an algebraic extension is the identity. -/
theorem rcfm_closure_auto [Algebra.IsAlgebraic K R] (σ : R →ₐ[K] R) (hσ : StrictMono σ) (x : R) :
    σ x = x := by
  have hx : IsIntegral K x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have h1 : {r : R | aeval r (minpoly K x) = 0}.Finite := by
    have h4 : ((minpoly K x).map (algebraMap K R)) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap K R).injective).2 (minpoly.ne_zero hx)
    refine (((minpoly K x).map (algebraMap K R)).roots.toFinset.finite_toSet).subset ?_
    intro r hr
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots h4, IsRoot.def, eval_map]
    exact hr
  have h2 : ∀ n : ℕ, σ^[n] x ∈ {r : R | aeval r (minpoly K x) = 0} := by
    intro n
    induction n with
    | zero => exact minpoly.aeval K x
    | succ n ih =>
      have h3 : aeval (σ^[n] x) (minpoly K x) = 0 := ih
      change aeval (σ^[n + 1] x) (minpoly K x) = 0
      rw [Function.iterate_succ_apply', aeval_algHom_apply, h3, map_zero]
  rcases lt_trichotomy (σ x) x with h3 | h3 | h3
  · exact absurd h1 (Set.infinite_of_injective_forall_mem
      (hσ.strictAnti_iterate_of_map_lt h3).injective h2)
  · exact h3
  · exact absurd h1 (Set.infinite_of_injective_forall_mem
      (hσ.strictMono_iterate_of_lt_map h3).injective h2)

end Uniqueness

/-- Two real closures have exactly one isomorphism over `K`, and it preserves the order. -/
theorem rcfm_closure_unique {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra K R]
    {R' : Type w} [Field R'] [LinearOrder R'] [IsStrictOrderedRing R'] [Algebra K R']
    (h : RcfmIsRealClosure K R) (h' : RcfmIsRealClosure K R') :
    ∃ φ : R ≃ₐ[K] R', StrictMono φ ∧ ∀ θ : R ≃ₐ[K] R', θ = φ := by
  have h1 : IsRealClosed R := rcfm_realClosed_iff.1 h.realClosed
  have h2 : IsRealClosed R' := rcfm_realClosed_iff.1 h'.realClosed
  have h3 := h.isAlgebraic
  have h4 := h'.isAlgebraic
  obtain ⟨φ⟩ := rcfm_closure_hom h.strictMono h'.strictMono
  let e : R ≃ₐ[K] R' :=
    AlgEquiv.ofBijective φ ⟨φ.toRingHom.injective, rcfm_closure_surjective φ⟩
  refine ⟨e, rcfm_strictMono (e : R →+* R'), fun θ => AlgEquiv.ext fun x => ?_⟩
  have h5 : StrictMono ((θ.trans e.symm : R ≃ₐ[K] R) : R →ₐ[K] R) :=
    rcfm_strictMono (((θ.trans e.symm : R ≃ₐ[K] R) : R →ₐ[K] R) : R →+* R)
  have h6 : e.symm (θ x) = x := rcfm_closure_auto _ h5 x
  rw [← h6, e.apply_symm_apply, h6]

/-- **Existence and uniqueness of the real closure.** "Let `(K, <)` be an ordered field. 1. `(K, <)`
has a real closure. 2. If `R` and `R'` are real closures of `(K, <)`, then there is exactly one
isomorphism of fields `φ : R → R'` that is the identity on `K`. It preserves the order."

In Lean: an isomorphism that is the identity on `K` is an element of `R ≃ₐ[K] R'`. The real closure
of part 1 is in the universe of `K`. -/
@[book "thm:rcfm-real-closure"]
theorem rcfm_real_closure (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (∃ (R : Type u) (_ : Field R) (_ : LinearOrder R) (_ : IsStrictOrderedRing R)
      (_ : Algebra K R), RcfmIsRealClosure K R) ∧
    ∀ (R : Type v) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra K R]
      (R' : Type w) [Field R'] [LinearOrder R'] [IsStrictOrderedRing R'] [Algebra K R'],
      RcfmIsRealClosure K R → RcfmIsRealClosure K R' →
        ∃ φ : R ≃ₐ[K] R', StrictMono φ ∧ ∀ θ : R ≃ₐ[K] R', θ = φ :=
  ⟨rcfm_exists_closure K, fun _ _ _ _ _ _ _ _ _ _ h h' => rcfm_closure_unique h h'⟩

/-- **The algebraic part of a real closed field.** "Let `R` be real closed, and let `K ⊆ R` be a
subfield with the order of `R`. Then the set `Kᵃ` of the elements of `R` that are algebraic over `K`
is a real closure of `K`."

In Lean: `K` is an ordered field with an algebra structure on `R` whose map preserves `<`. The set
`Kᵃ` is Mathlib's `algebraicClosure K R`, with the order of `R`. -/
@[book "cor:rcfm-algebraic-part"]
theorem rcfm_algebraic_part (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (R : Type v) [Field R] [IsRealClosed R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra K R]
    (h : StrictMono (algebraMap K R)) : RcfmIsRealClosure K (algebraicClosure K R) := by
  have hI : Algebra.IsIntegral K (algebraicClosure K R) :=
    Algebra.isAlgebraic_iff_isIntegral.1 inferInstance
  have hmem : ∀ x : R, IsIntegral (algebraicClosure K R) x → x ∈ algebraicClosure K R := by
    intro x hx
    rw [mem_algebraicClosure_iff]
    exact (isIntegral_trans (R := K) x hx).isAlgebraic
  refine ⟨rcfm_realClosed_iff.2 (IsRealClosed.of_linearOrderedField ?_ ?_), inferInstance,
    fun x y hxy => h hxy⟩
  · intro x hx
    obtain ⟨r, hr⟩ := IsRealClosed.nonneg_iff_isSquare.1 (show (0 : R) ≤ x from hx)
    have h1 : r ∈ algebraicClosure K R := by
      refine hmem r (IsIntegral.of_pow (n := 2) two_pos ?_)
      rw [sq, ← hr]
      exact isIntegral_algebraMap (x := x)
    exact ⟨⟨r, h1⟩, Subtype.ext hr⟩
  · intro f hf
    have hf0 : f ≠ 0 := by
      rintro rfl
      simp at hf
    obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree
      (f := f.map (algebraMap (algebraicClosure K R) R)) (by rwa [natDegree_map])
    have h1 : aeval r f = 0 := by
      rw [aeval_def, ← eval_map]
      exact hr
    have h2 : IsAlgebraic (algebraicClosure K R) r := ⟨f, hf0, h1⟩
    refine ⟨⟨r, hmem r h2.isIntegral⟩, ?_⟩
    refine (algebraMap (algebraicClosure K R) R).injective ?_
    rw [map_zero, ← eval_map_apply]
    exact hr

end Math3.F8
