/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch06SturmLine
import Mathlib.Data.Multiset.DershowitzManna

/-!
# F8 Chapter 6: sign tables and the algorithm of Cohen and Hörmander

* The theorem of Rolle in a real closed field, `rcfm_rolle`, and the signs of a polynomial between
  two neighbor points, `rcfm_gap_sign` and `rcfm_cross_sign`.
* The sign table of a list of polynomials, `RcfmIsSignTable`. It is unique,
  `rcfm_sign_table_unique`.
* The algorithm, `rcfmCohenHormander`, and its correctness, `rcfm_cohen_hormander`. The algorithm
  is a function on lists of polynomials over an ordered field `K`. It uses only the coefficients in
  `K` and their signs, and it gives the table for each real closed field above `K`.
-/

namespace Math3.F8

open Polynomial

universe u v

section Rolle

variable {R : Type v} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]

omit [IsStrictOrderedRing R] [IsRealClosed R] in
/-- The first root after `a`. -/
theorem rcfm_first_root {p : R[X]} (hp : p ≠ 0) {a b : R} (hab : a < b) (hb : p.eval b = 0) :
    ∃ b', a < b' ∧ b' ≤ b ∧ p.eval b' = 0 ∧ ∀ x, a < x → x < b' → p.eval x ≠ 0 := by
  classical
  have h1 : ∀ x, x ∈ p.roots.toFinset.filter (a < ·) ↔ p.eval x = 0 ∧ a < x := fun x => by
    rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
  obtain ⟨m, hm, h⟩ := Finset.exists_min_image (p.roots.toFinset.filter (a < ·)) id
    ⟨b, (h1 b).2 ⟨hb, hab⟩⟩
  rw [h1] at hm
  refine ⟨m, hm.2, h b ((h1 b).2 ⟨hb, hab⟩), hm.1, fun x hx hxm h0 => ?_⟩
  exact absurd (h x ((h1 x).2 ⟨h0, hx⟩)) (not_le.2 hxm)

omit [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R] in
/-- A root splits off with its full multiplicity. -/
theorem rcfm_root_factor {p : R[X]} (hp : p ≠ 0) {a : R} (ha : p.eval a = 0) :
    ∃ (m : ℕ) (q : R[X]), p = (X - C a) ^ (m + 1) * q ∧ q.eval a ≠ 0 := by
  obtain ⟨q, h1, h2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp a
  have h3 : 0 < p.rootMultiplicity a := (rootMultiplicity_pos hp).2 ha
  refine ⟨p.rootMultiplicity a - 1, q, ?_, fun h => h2 (dvd_iff_isRoot.2 h)⟩
  rw [Nat.sub_add_cancel h3]
  exact h1

/-- Without a root between them the two values have the same sign. -/
theorem rcfm_same_sign (p : R[X]) {a b : R} (hab : a ≤ b)
    (h : ∀ c ∈ Set.Icc a b, p.eval c ≠ 0) : 0 < p.eval a * p.eval b := by
  have hs := rcfm_sign_eq p hab h
  rcases lt_or_gt_of_ne (h a ⟨le_rfl, hab⟩) with h1 | h1
  · rw [sign_neg h1] at hs
    exact mul_pos_of_neg_of_neg h1 (sign_eq_neg_one_iff.1 hs.symm)
  · rw [sign_pos h1] at hs
    exact mul_pos h1 (sign_eq_one_iff.1 hs.symm)

/-- The theorem of Rolle for polynomials over a real closed field. -/
theorem rcfm_rolle {p : R[X]} (hp : p ≠ 0) {a b : R} (hab : a < b) (ha : p.eval a = 0)
    (hb : p.eval b = 0) : ∃ c ∈ Set.Ioo a b, (derivative p).eval c = 0 := by
  obtain ⟨b', h1, h2, h3, h4⟩ := rcfm_first_root hp hab hb
  obtain ⟨m, p₁, e1, n1⟩ := rcfm_root_factor hp ha
  have hp1 : p₁ ≠ 0 := by
    rintro rfl
    exact n1 eval_zero
  have hb1 : p₁.eval b' = 0 := by
    have h := h3
    rw [e1, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (sub_ne_zero.2 h1.ne'))
  obtain ⟨n, q, e2, n2⟩ := rcfm_root_factor hp1 hb1
  have hqa : q.eval a ≠ 0 := by
    intro h
    apply n1
    rw [e2, eval_mul, h, mul_zero]
  have hq : ∀ c ∈ Set.Icc a b', q.eval c ≠ 0 := by
    rintro c ⟨hc1, hc2⟩ h
    rcases hc1.eq_or_lt with h5 | h5
    · exact hqa (by rw [h5]; exact h)
    rcases hc2.eq_or_lt with h6 | h6
    · exact n2 (by rw [← h6]; exact h)
    · exact h4 c h5 h6 (by rw [e1, e2, eval_mul, eval_mul, h, mul_zero, mul_zero])
  have hpos := rcfm_same_sign q h1.le hq
  let r : R[X] := (C ((m : R) + 1) * (X - C b') + C ((n : R) + 1) * (X - C a)) * q +
    (X - C a) * (X - C b') * derivative q
  have hd : derivative p = (X - C a) ^ m * (X - C b') ^ n * r := by
    rw [e1, e2, derivative_mul, derivative_mul, derivative_X_sub_C_pow, derivative_X_sub_C_pow]
    simp only [r, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have hr : r.eval a * r.eval b' < 0 := by
    have e : r.eval a * r.eval b' =
        -(((m : R) + 1) * ((n : R) + 1) * ((b' - a) * (b' - a)) * (q.eval a * q.eval b')) := by
      simp only [r, eval_add, eval_mul, eval_sub, eval_X, eval_C]
      ring
    have h5 : 0 < b' - a := sub_pos.2 h1
    rw [e, neg_lt_zero]
    exact mul_pos (mul_pos (mul_pos (by positivity) (by positivity)) (mul_pos h5 h5)) hpos
  obtain ⟨c, hc, h0⟩ := rcfm_ivp r h1 hr
  exact ⟨c, ⟨hc.1, hc.2.trans_le h2⟩, by rw [hd, eval_mul, h0, mul_zero]⟩

variable {p : R[X]} {a b : R}

/-- If the derivative has no root between `a` and `b`, then `p` has at most one root there. -/
theorem rcfm_one_root (hd : ∀ c ∈ Set.Ioo a b, (derivative p).eval c ≠ 0) {x y : R} (hax : a ≤ x)
    (hxy : x < y) (hyb : y ≤ b) (hx : p.eval x = 0) : p.eval y ≠ 0 := by
  intro hy
  have hp : p ≠ 0 := by
    rintro rfl
    obtain ⟨c, h1, h2⟩ := exists_between hxy
    exact hd c ⟨hax.trans_lt h1, h2.trans_le hyb⟩ (by rw [derivative_zero, eval_zero])
  obtain ⟨c, hc, h0⟩ := rcfm_rolle hp hxy hx hy
  exact hd c ⟨hax.trans_lt hc.1, hc.2.trans_le hyb⟩ h0

/-- If the derivative has no root between `a` and `b`, then `p` changes its sign at a root. -/
theorem rcfm_crossing (hd : ∀ c ∈ Set.Ioo a b, (derivative p).eval c ≠ 0) {c : R}
    (hc : c ∈ Set.Ioo a b) (h0 : p.eval c = 0) : p.eval a * p.eval b < 0 := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 (show p.IsRoot c from h0)
  have hqc : q.eval c ≠ 0 := by
    intro h
    apply hd c hc
    simp only [hq, derivative_mul, eval_add, eval_mul, h, eval_sub, eval_X, eval_C, sub_self,
      mul_zero, zero_mul, add_zero]
  have hno : ∀ x ∈ Set.Icc a b, q.eval x ≠ 0 := by
    rintro x ⟨h1, h2⟩ h
    have hx : p.eval x = 0 := by rw [hq, eval_mul, h, mul_zero]
    rcases lt_trichotomy x c with h3 | h3 | h3
    · exact rcfm_one_root hd h1 h3 hc.2.le hx h0
    · exact hqc (by rw [← h3]; exact h)
    · exact rcfm_one_root hd hc.1.le h3 h2 h0 hx
  have hpos := rcfm_same_sign q (hc.1.trans hc.2).le hno
  have e : p.eval a * p.eval b = -((c - a) * (b - c) * (q.eval a * q.eval b)) := by
    simp only [hq, eval_mul, eval_sub, eval_X, eval_C]
    ring
  rw [e, neg_lt_zero]
  exact mul_pos (mul_pos (sub_pos.2 hc.1) (sub_pos.2 hc.2)) hpos

/-- No new root: `p` has the sign of an end where it is not `0`. -/
theorem rcfm_gap_sign (hd : ∀ c ∈ Set.Ioo a b, (derivative p).eval c ≠ 0)
    (h : ¬ p.eval a * p.eval b < 0) {x : R} (hx : x ∈ Set.Ioo a b) :
    SignType.sign (p.eval x) =
      if SignType.sign (p.eval a) = 0 then SignType.sign (p.eval b)
      else SignType.sign (p.eval a) := by
  have h1 : ∀ c ∈ Set.Ioo a b, p.eval c ≠ 0 := fun c hc h0 => h (rcfm_crossing hd hc h0)
  split_ifs with h2
  · rw [sign_eq_zero_iff] at h2
    refine rcfm_sign_eq p hx.2.le fun c hc h0 => ?_
    rcases hc.2.eq_or_lt with h3 | h3
    · exact rcfm_one_root hd le_rfl (hx.1.trans hx.2) le_rfl h2 (by rw [← h3]; exact h0)
    · exact h1 c ⟨hx.1.trans_le hc.1, h3⟩ h0
  · rw [sign_eq_zero_iff] at h2
    refine (rcfm_sign_eq p hx.1.le fun c hc h0 => ?_).symm
    rcases hc.1.eq_or_lt with h3 | h3
    · exact h2 (by rw [h3]; exact h0)
    · exact h1 c ⟨h3, hc.2.trans_lt hx.2⟩ h0

/-- Opposite signs at the ends: one new root, and `p` has the signs of the ends beside it. -/
theorem rcfm_cross_sign (hab : a < b) (hd : ∀ c ∈ Set.Ioo a b, (derivative p).eval c ≠ 0)
    (h : p.eval a * p.eval b < 0) : ∃ c ∈ Set.Ioo a b, p.eval c = 0 ∧
      (∀ x, a < x → x < c → SignType.sign (p.eval x) = SignType.sign (p.eval a)) ∧
      ∀ x, c < x → x < b → SignType.sign (p.eval x) = SignType.sign (p.eval b) := by
  obtain ⟨c, hc, h0⟩ := rcfm_ivp p hab h
  refine ⟨c, hc, h0, fun x h1 h2 => ?_, fun x h1 h2 => ?_⟩
  · refine (rcfm_sign_eq p h1.le fun y hy h3 => ?_).symm
    exact rcfm_one_root hd hy.1 (hy.2.trans_lt h2) hc.2.le h3 h0
  · refine rcfm_sign_eq p h2.le fun y hy h3 => ?_
    exact rcfm_one_root hd hc.1.le (h1.trans_le hy.1) hy.2 h0 h3

end Rolle

section Table

variable {R : Type v} [Field R] [LinearOrder R]

/-- The signs of the members of a list at the point `x`. -/
def rcfmSigns (L : List R[X]) (x : R) : List SignType :=
  L.map fun p => SignType.sign (p.eval x)

/-- The cells above `lo` with the points `rs`, from left to right, and the signs on them. The list
`v` has the signs on the first open interval. Each point has a pair `(u, w)`: the signs at the
point, and the signs on the open interval after it. -/
inductive RcfmCells (L : List R[X]) : WithBot R → List R → List SignType →
    List (List SignType × List SignType) → Prop
  | last {lo : WithBot R} {v : List SignType} (h : ∀ x : R, lo < x → rcfmSigns L x = v) :
      RcfmCells L lo [] v []
  | cons {lo : WithBot R} {r : R} {rs : List R} {v u w : List SignType}
      {T : List (List SignType × List SignType)}
      (h : ∀ x : R, lo < x → x < r → rcfmSigns L x = v) (hr : rcfmSigns L r = u)
      (hT : RcfmCells L r rs w T) : RcfmCells L lo (r :: rs) v ((u, w) :: T)

/-- **Sign table.** "Let `R` be real closed, and let `p_1, …, p_m ∈ R[x]`. Let `r_1 < … < r_k` be
the roots in `R` of the `p_i` that are not constant. The cells are the points `r_1, …, r_k` and the
open intervals `(-∞, r_1)`, `(r_1, r_2)`, …, `(r_k, ∞)`, or the line `R` if `k = 0`. [...] each
`p_i` has one sign on each cell. The sign table of the list is the sequence of the cells from left
to right, each with the signs `-1`, `0` or `1` of `p_1, …, p_m` on it."

In Lean: `RcfmIsSignTable L T` says that `T` is the sign table of the list `L`. The first part of
`T` has the signs on the first interval, and the second part has for each root the signs at the root
and the signs on the interval after it. The table is unique by `rcfm_sign_table_unique`, and it
exists by `rcfm_cohen_hormander`. -/
@[book "def:rcfm-sign-table"]
def RcfmIsSignTable (L : List R[X])
    (T : List SignType × List (List SignType × List SignType)) : Prop :=
  ∃ rs : List R, rs.Pairwise (· < ·) ∧
    (∀ x, x ∈ rs ↔ ∃ p ∈ L, 0 < p.natDegree ∧ p.IsRoot x) ∧ RcfmCells L ⊥ rs T.1 T.2

omit [Field R] in
/-- Two sorted lists with the same members are equal. -/
theorem rcfm_sorted_ext : ∀ {l l' : List R}, l.Pairwise (· < ·) → l'.Pairwise (· < ·) →
    (∀ x, x ∈ l ↔ x ∈ l') → l = l'
  | [], [], _, _, _ => rfl
  | [], b :: l', _, _, h => absurd ((h b).2 List.mem_cons_self) List.not_mem_nil
  | a :: l, [], _, _, h => absurd ((h a).1 List.mem_cons_self) List.not_mem_nil
  | a :: l, b :: l', h1, h2, h => by
    rw [List.pairwise_cons] at h1 h2
    have hab : a = b := by
      rcases List.mem_cons.1 ((h a).1 List.mem_cons_self) with h3 | h3
      · exact h3
      rcases List.mem_cons.1 ((h b).2 List.mem_cons_self) with h4 | h4
      · exact h4.symm
      · exact absurd (h1.1 b h4) (h2.1 a h3).asymm
    subst hab
    rw [rcfm_sorted_ext h1.2 h2.2 fun x => ⟨fun hx => ?_, fun hx => ?_⟩]
    · exact (List.mem_cons.1 ((h x).1 (List.mem_cons_of_mem _ hx))).resolve_left (h1.1 x hx).ne'
    · exact (List.mem_cons.1 ((h x).2 (List.mem_cons_of_mem _ hx))).resolve_left (h2.1 x hx).ne'

variable [IsStrictOrderedRing R]

theorem rcfm_exists_between {lo : WithBot R} {r : R} (h : lo < r) :
    ∃ x : R, lo < x ∧ x < r := by
  induction lo using WithBot.recBotCoe with
  | bot => exact ⟨r - 1, WithBot.bot_lt_coe _, sub_one_lt r⟩
  | coe a =>
    obtain ⟨x, h1, h2⟩ := exists_between (WithBot.coe_lt_coe.1 h)
    exact ⟨x, WithBot.coe_lt_coe.2 h1, h2⟩

theorem rcfm_cells_unique {L : List R[X]} {lo : WithBot R} {rs : List R} {v : List SignType}
    {T : List (List SignType × List SignType)} (h : RcfmCells L lo rs v T) :
    (∀ r ∈ rs, lo < (r : WithBot R)) → rs.Pairwise (· < ·) → ∀ v' T', RcfmCells L lo rs v' T' →
      v = v' ∧ T = T' := by
  induction h with
  | @last lo v h =>
    rintro - - v' T' (h' | _)
    have h1 : ∃ x : R, lo < x := by
      induction lo using WithBot.recBotCoe with
      | bot => exact ⟨0, WithBot.bot_lt_coe _⟩
      | coe a => exact ⟨a + 1, WithBot.coe_lt_coe.2 (lt_add_one a)⟩
    obtain ⟨x, hx⟩ := h1
    exact ⟨(h x hx).symm.trans (h' x hx), rfl⟩
  | @cons lo r rs v u w T h hr hT ih =>
    intro h1 h2 v' T' h3
    cases h3 with
    | cons h' hr' hT' =>
      rw [List.pairwise_cons] at h2
      obtain ⟨x, hx1, hx2⟩ := rcfm_exists_between (h1 r List.mem_cons_self)
      obtain ⟨e1, e2⟩ := ih (fun s hs => WithBot.coe_lt_coe.2 (h2.1 s hs)) h2.2 _ _ hT'
      exact ⟨(h x hx1 hx2).symm.trans (h' x hx1 hx2), by rw [e1, e2, ← hr, ← hr']⟩

/-- A list of polynomials has at most one sign table. -/
theorem rcfm_sign_table_unique {L : List R[X]}
    {T T' : List SignType × List (List SignType × List SignType)} (h : RcfmIsSignTable L T)
    (h' : RcfmIsSignTable L T') : T = T' := by
  obtain ⟨rs, h1, h2, h3⟩ := h
  obtain ⟨rs', h1', h2', h3'⟩ := h'
  obtain rfl := rcfm_sorted_ext h1 h1' fun x => (h2 x).trans (h2' x).symm
  obtain ⟨e1, e2⟩ := rcfm_cells_unique h3 (fun r _ => WithBot.bot_lt_coe r) h1 _ _ h3'
  exact Prod.ext e1 e2

end Table

section Algorithm

variable {K : Type u} [Field K]

/-- The signs on one cell, as a function of the polynomial. Only its values at the members of the
list have a meaning. -/
abbrev RcfmRow (K : Type u) [Field K] : Type u := K[X] → SignType

open scoped Classical in
/-- Step 2, first part: the other members of `L`, and `p'`. -/
noncomputable def rcfmOthers (p : K[X]) (L : List K[X]) : List K[X] :=
  L.erase p ++ [derivative p]

open scoped Classical in
theorem rcfm_others_mem {p q : K[X]} {L : List K[X]} (h : q ≠ p) (hq : q ∈ L) :
    q ∈ rcfmOthers p L :=
  List.mem_append_left _ ((List.mem_erase_of_ne h).2 hq)

open scoped Classical in
theorem rcfm_others_perm {p : K[X]} {L : List K[X]} (hp : p ∈ L) :
    ∃ E : List K[X], rcfmOthers p L = E ++ [derivative p] ∧ L.Perm (p :: E) ∧ ∀ q ∈ E, q ∈ L :=
  ⟨_, rfl, List.perm_cons_erase hp, fun _ h => List.mem_of_mem_erase h⟩

/-- Step 2: the list `L'`. It has also the remainder of `p` after division by each polynomial of
the first part that is not constant. -/
noncomputable def rcfmNext (p : K[X]) (L : List K[X]) : List K[X] :=
  rcfmOthers p L ++
    ((rcfmOthers p L).filter fun q => decide (0 < q.natDegree)).map fun q => p % q

/-- Step 4: a point with the signs `u` is known. -/
def RcfmKnown (p : K[X]) (L : List K[X]) (u : RcfmRow K) : Prop :=
  ∃ q ∈ rcfmOthers p L, 0 < q.natDegree ∧ u q = 0

open scoped Classical in
/-- Step 4: at a known point `p` has the sign of the remainder of `p` after division by `q`, where
`q` vanishes at the point. -/
noncomputable def rcfmPoint (p : K[X]) (L : List K[X]) (u : RcfmRow K) : RcfmRow K :=
  if h : RcfmKnown p L u then Function.update u p (u (p % h.choose)) else u

open scoped Classical in
/-- Step 5: the interval between two neighbors, where `p` has the signs `sl` and `sr`. -/
noncomputable def rcfmGap (p : K[X]) (sl sr : SignType) (v : RcfmRow K) :
    RcfmRow K × List (RcfmRow K × RcfmRow K) :=
  if sl * sr = -1 then
    (Function.update v p sl, [(Function.update v p 0, Function.update v p sr)])
  else (Function.update v p (if sl = 0 then sr else sl), [])

/-- Step 5 for all intervals from left to right. The sign of `p` at the left end is `sl`, and the
sign at `∞` is `sr`. -/
noncomputable def rcfmFill (p : K[X]) (sr : SignType) :
    SignType → RcfmRow K → List (RcfmRow K × RcfmRow K) →
      RcfmRow K × List (RcfmRow K × RcfmRow K)
  | sl, v, [] => rcfmGap p sl sr v
  | sl, v, c :: T => ((rcfmGap p sl (c.1 p) v).1,
      (rcfmGap p sl (c.1 p) v).2 ++
        (c.1, (rcfmFill p sr (c.1 p) c.2 T).1) :: (rcfmFill p sr (c.1 p) c.2 T).2)

/-- The order for the end of the algorithm: a member of a multiset of degrees goes out, and any
number of smaller degrees come in. -/
local instance (priority := high) rcfmDegreesRel : WellFoundedRelation (Multiset ℕ) where
  rel := Multiset.IsDershowitzMannaLT
  wf := Multiset.wellFounded_isDershowitzMannaLT

theorem rcfm_mod_natDegree (p : K[X]) {q : K[X]} (hq : 0 < q.natDegree) :
    (p % q).natDegree < q.natDegree := by
  have h0 : q ≠ 0 := by
    rintro rfl
    exact absurd hq (by rw [natDegree_zero]; exact lt_irrefl 0)
  by_cases h : p % q = 0
  · rw [h, natDegree_zero]
    exact hq
  · exact natDegree_lt_natDegree h (degree_mod_lt p h0)

/-- The degrees of `L'` are smaller than the degrees of `L`. So the algorithm stops. -/
theorem rcfm_next_lt {p : K[X]} {L : List K[X]} (hp : p ∈ L) (h0 : 0 < p.natDegree)
    (h : ∀ q ∈ L, q.natDegree ≤ p.natDegree) :
    Multiset.IsDershowitzMannaLT (((rcfmNext p L).map natDegree : List ℕ) : Multiset ℕ)
      ((L.map natDegree : List ℕ) : Multiset ℕ) := by
  have hd : (derivative p).natDegree < p.natDegree := natDegree_derivative_lt h0.ne'
  obtain ⟨E, hE, hE1, hE2⟩ := rcfm_others_perm hp
  refine ⟨((E.map natDegree : List ℕ) : Multiset ℕ),
    ((([derivative p] ++ ((rcfmOthers p L).filter fun q => decide (0 < q.natDegree)).map
      fun q => p % q).map natDegree : List ℕ) : Multiset ℕ),
    (([p.natDegree] : List ℕ) : Multiset ℕ), ?_, ?_, ?_, ?_⟩
  · exact fun h1 => List.cons_ne_nil _ _ ((Multiset.coe_eq_zero _).1 h1)
  · rw [Multiset.coe_add, ← List.map_append, ← List.append_assoc, ← hE, rcfmNext]
  · rw [Multiset.coe_add, Multiset.coe_eq_coe]
    exact (hE1.map natDegree).trans (List.perm_append_singleton _ _).symm
  · intro y hy
    refine ⟨p.natDegree, List.mem_singleton.2 rfl, ?_⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hy)
    rcases List.mem_append.1 hq with h1 | h1
    · rw [List.mem_singleton.1 h1]
      exact hd
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h1
      obtain ⟨h2, h3⟩ := List.mem_filter.1 ht
      refine (rcfm_mod_natDegree p (of_decide_eq_true h3)).trans_le ?_
      rw [hE] at h2
      rcases List.mem_append.1 h2 with h4 | h4
      · exact h t (hE2 t h4)
      · rw [List.mem_singleton.1 h4]
        exact hd.le

variable [LinearOrder K]

open scoped Classical in
/-- Steps 4, 5 and 6: from the table of `L'` to the table of `L`. The points that are not known go
out, then the new points come in, and then the points go out that are not roots of a member of `L`
that is not constant. If a point goes out, the interval before it and the interval after it become
one interval. -/
noncomputable def rcfmStep (p : K[X]) (L : List K[X])
    (T : RcfmRow K × List (RcfmRow K × RcfmRow K)) : RcfmRow K × List (RcfmRow K × RcfmRow K) :=
  let T' := rcfmFill p (SignType.sign p.leadingCoeff)
    (SignType.sign ((-1) ^ p.natDegree * p.leadingCoeff)) T.1
    ((T.2.filter fun c => decide (RcfmKnown p L c.1)).map fun c => (rcfmPoint p L c.1, c.2))
  (T'.1, T'.2.filter fun c => decide (∃ q ∈ L, 0 < q.natDegree ∧ c.1 q = 0))

open scoped Classical in
/-- The algorithm with the signs as functions of the polynomial. -/
noncomputable def rcfmRows : List K[X] → RcfmRow K × List (RcfmRow K × RcfmRow K)
  | L => if h : ∃ p ∈ L, 0 < p.natDegree ∧ ∀ q ∈ L, q.natDegree ≤ p.natDegree then
      rcfmStep h.choose L (rcfmRows (rcfmNext h.choose L))
    else (fun q => SignType.sign (q.coeff 0), [])
termination_by L => ((L.map natDegree : List ℕ) : Multiset ℕ)
decreasing_by exact rcfm_next_lt h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2

/-- **Algorithm of Cohen and Hörmander.** "Input: a list `L` of polynomials in `R[x]`. Output: the
sign table of `L`." The steps of the book:

1. "If each member of `L` is constant, return one cell, the line, with the signs of the constants."
   In Lean this is the last case of `rcfmRows`.
2. "Let `p` be a member of `L` of the largest degree `d ≥ 1`. Let `L'` be the list of the other
   members of `L` and `p'`. Add to `L'` the remainder of `p` after division by each of these
   polynomials that is not constant." This is `rcfmNext`.
3. "Compute the sign table of `L'` with this algorithm." This is the recursive call in `rcfmRows`.
4. The known points, and the sign of `p` there: `RcfmKnown` and `rcfmPoint`.
5. The new points: `rcfmGap` and `rcfmFill`.
6. The points that go out, and the joined intervals: `rcfmStep`.

In Lean: the function takes a list of polynomials over any ordered field `K`, and it does not see
the roots. It uses only remainders, derivatives, leading coefficients and signs of elements of `K`.
Lean accepts the recursion because the degrees go down in the order of `rcfm_next_lt`. -/
@[book "alg:rcfm-cohen-hormander"]
noncomputable def rcfmCohenHormander (L : List K[X]) :
    List SignType × List (List SignType × List SignType) :=
  (L.map (rcfmRows L).1, (rcfmRows L).2.map fun c => (L.map c.1, L.map c.2))

end Algorithm

section Samples

variable {R : Type v} [LinearOrder R] {β : Type u}

/-- A list of points with rows between `lo` and `hi`. Each interval has a sample point with its
row. -/
inductive RcfmSamp (I P : R → β → Prop) (hi : R) : R → β → List (R × β × β) → Prop
  | last {lo : R} {v : β} (x : R) (h1 : lo < x) (h2 : x < hi) (h : I x v) :
      RcfmSamp I P hi lo v []
  | cons {lo : R} {v : β} {r : R} {u w : β} {A : List (R × β × β)} (x : R) (h1 : lo < x)
      (h2 : x < r) (h : I x v) (hr : P r u) (hA : RcfmSamp I P hi r w A) :
      RcfmSamp I P hi lo v ((r, u, w) :: A)

namespace RcfmSamp

variable {I I' P Q : R → β → Prop} {hi hi' lo lo' : R} {v w : β} {A : List (R × β × β)}

theorem lt (h : RcfmSamp I P hi lo v A) : lo < hi := by
  induction h with
  | last x h1 h2 _ => exact h1.trans h2
  | cons x h1 h2 _ _ _ ih => exact (h1.trans h2).trans ih

theorem mono (hh : hi ≤ hi') (hI : ∀ x v, I x v → I' x v) (hP : ∀ x v, P x v → Q x v)
    (h : RcfmSamp I P hi lo v A) : ∀ lo', lo' ≤ lo → RcfmSamp I' Q hi' lo' v A := by
  induction h with
  | last x h1 h2 h => exact fun lo' hl => .last x (hl.trans_lt h1) (h2.trans_le hh) (hI _ _ h)
  | cons x h1 h2 h hr _ ih =>
    exact fun lo' hl => .cons x (hl.trans_lt h1) h2 (hI _ _ h) (hP _ _ hr) (ih _ le_rfl)

/-- The first interval grows to the left. -/
theorem head (h : RcfmSamp I P hi lo w A) {x : R} (h1 : lo' < x) (h2 : x < lo) (hx : I x v) :
    RcfmSamp I P hi lo' v A := by
  cases h with
  | last y h3 h4 _ => exact .last x h1 ((h2.trans h3).trans h4) hx
  | cons y h3 h4 _ hr hA => exact .cons x h1 ((h2.trans h3).trans h4) hx hr hA

/-- Points can go out. -/
theorem filter (g : R × β × β → Bool) (hQ : ∀ r u w, g (r, u, w) = true → P r u → Q r u)
    (h : RcfmSamp I P hi lo v A) : RcfmSamp I Q hi lo v (A.filter g) := by
  induction h with
  | last x h1 h2 h => exact .last x h1 h2 h
  | @cons lo v r u w A x h1 h2 h hr _ ih =>
    by_cases hg : g (r, u, w) = true
    · rw [List.filter_cons_of_pos hg]
      exact .cons x h1 h2 h (hQ _ _ _ hg hr) ih
    · rw [List.filter_cons_of_neg hg]
      exact ih.head h1 h2 h

theorem map (m : β → β) (hm : ∀ r u, P r u → Q r (m u)) (h : RcfmSamp I P hi lo v A) :
    RcfmSamp I Q hi lo v (A.map fun c => (c.1, m c.2.1, c.2.2)) := by
  induction h with
  | last x h1 h2 h => exact .last x h1 h2 h
  | cons x h1 h2 h hr _ ih => exact .cons x h1 h2 h (hm _ _ hr) ih

theorem append {b : R} {u : β} {B : List (R × β × β)} (h : RcfmSamp I P b lo v B) (hu : P b u)
    (hA : RcfmSamp I P hi b w A) : RcfmSamp I P hi lo v (B ++ (b, u, w) :: A) := by
  induction h with
  | last x h1 h2 h => exact .cons x h1 h2 h hu hA
  | cons x h1 h2 h hr _ ih => exact .cons x h1 h2 h hr ih

theorem mem (h : RcfmSamp I P hi lo v A) : ∀ r ∈ A.map Prod.fst, lo < r ∧ r < hi := by
  induction h with
  | last => exact fun r hr => absurd hr List.not_mem_nil
  | cons x h1 h2 _ _ hA ih =>
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨h1.trans h2, hA.lt⟩
    · exact ⟨(h1.trans h2).trans (ih s hs).1, (ih s hs).2⟩

theorem sorted (h : RcfmSamp I P hi lo v A) : (A.map Prod.fst).Pairwise (· < ·) := by
  induction h with
  | last => exact List.Pairwise.nil
  | cons x h1 h2 _ _ hA ih => exact List.pairwise_cons.2 ⟨fun s hs => (hA.mem s hs).1, ih⟩

theorem point (h : RcfmSamp I P hi lo v A) : ∀ c ∈ A, P c.1 c.2.1 := by
  induction h with
  | last => exact fun c hc => absurd hc List.not_mem_nil
  | cons x h1 h2 _ hr _ ih =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hr
    · exact ih c hc

end RcfmSamp

end Samples

section Correct

variable {K : Type u} [Field K]
variable {R : Type v} [Field R] [LinearOrder R]

/-- The function `v` gives the signs at `x` of the members of `S`. -/
def RcfmRowAt (f : K →+* R) (S : List K[X]) (x : R) (v : RcfmRow K) : Prop :=
  ∀ q ∈ S, SignType.sign ((q.map f).eval x) = v q

open scoped Classical in
theorem RcfmRowAt.update {f : K →+* R} {S : List K[X]} {x : R} {v : RcfmRow K} {p : K[X]}
    {s : SignType} (h : RcfmRowAt f S x v) (hs : SignType.sign ((p.map f).eval x) = s) :
    RcfmRowAt f (p :: S) x (Function.update v p s) := by
  intro q hq
  by_cases hqp : q = p
  · subst hqp
    rw [Function.update_self]
    exact hs
  · rw [Function.update_of_ne hqp]
    exact h q ((List.mem_cons.1 hq).resolve_left hqp)

/-- A table for the list `S` with its points. The points are the roots of the members that are not
constant. -/
def RcfmTab (f : K →+* R) (S : List K[X]) (T : RcfmRow K × List (RcfmRow K × RcfmRow K)) : Prop :=
  ∃ (lo hi : R) (A : List (R × RcfmRow K × RcfmRow K)), T.2 = A.map Prod.snd ∧
    RcfmSamp (RcfmRowAt f S) (RcfmRowAt f S) hi lo T.1 A ∧
    ∀ x, x ∈ A.map Prod.fst ↔ ∃ q ∈ S, 0 < q.natDegree ∧ (q.map f).eval x = 0

omit [LinearOrder R] in
/-- Division: at a root of `q` the polynomial has the value of its remainder. -/
theorem rcfm_mod_eval (f : K →+* R) (p : K[X]) {q : K[X]} {x : R} (h : (q.map f).eval x = 0) :
    ((p % q).map f).eval x = (p.map f).eval x := by
  conv_rhs => rw [← EuclideanDomain.mod_add_div p q]
  rw [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, h, zero_mul, add_zero]

/-- Step 4 is correct. -/
theorem rcfm_point {f : K →+* R} {p : K[X]} {L : List K[X]} {x : R} {u : RcfmRow K}
    (h : RcfmRowAt f (rcfmNext p L) x u) (hk : RcfmKnown p L u) :
    RcfmRowAt f (p :: rcfmOthers p L) x (rcfmPoint p L u) := by
  classical
  obtain ⟨h1, h2, h3⟩ := hk.choose_spec
  have h4 : RcfmRowAt f (rcfmOthers p L) x u := fun q hq => h q (List.mem_append_left _ hq)
  have h5 : (hk.choose.map f).eval x = 0 := sign_eq_zero_iff.1 ((h4 _ h1).trans h3)
  have h6 : p % hk.choose ∈ rcfmNext p L := List.mem_append_right _
    (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h1, decide_eq_true h2⟩, rfl⟩)
  rw [rcfmPoint, dite_eq_left hk]
  refine h4.update ?_
  rw [← h _ h6, rcfm_mod_eval f p h5]

variable [IsStrictOrderedRing R] [IsRealClosed R]

/-- A polynomial that is constant or has no root between two points has one sign there. -/
theorem rcfm_sign_const (f : K →+* R) {q : K[X]} {x y : R}
    (h : 0 < q.natDegree → ∀ c ∈ Set.uIcc x y, (q.map f).eval c ≠ 0) :
    SignType.sign ((q.map f).eval x) = SignType.sign ((q.map f).eval y) := by
  rcases Nat.eq_zero_or_pos q.natDegree with h0 | h0
  · obtain ⟨c, hc⟩ := natDegree_eq_zero.1 h0
    rw [← hc, Polynomial.map_C, eval_C, eval_C]
  · have h1 := h h0
    rcases le_total x y with hxy | hxy
    · rw [Set.uIcc_of_le hxy] at h1
      exact rcfm_sign_eq _ hxy h1
    · rw [Set.uIcc_of_ge hxy] at h1
      exact (rcfm_sign_eq _ hxy h1).symm

section Steps

variable {f : K →+* R} {p : K[X]} {O : List K[X]}

/-- Step 5 is correct on one interval. -/
theorem rcfm_gap {a b : R} {v : RcfmRow K} (hab : a < b)
    (hd : ∀ c ∈ Set.Ioo a b, (derivative (p.map f)).eval c ≠ 0)
    (hO : ∀ q ∈ O, 0 < q.natDegree → ∀ c ∈ Set.Ioo a b, (q.map f).eval c ≠ 0) {x : R}
    (hx : x ∈ Set.Ioo a b) (h : RcfmRowAt f O x v) :
    ∃ B : List (R × RcfmRow K × RcfmRow K),
      (rcfmGap p (SignType.sign ((p.map f).eval a)) (SignType.sign ((p.map f).eval b)) v).2 =
        B.map Prod.snd ∧
      RcfmSamp (RcfmRowAt f (p :: O)) (RcfmRowAt f (p :: O)) b a
        (rcfmGap p (SignType.sign ((p.map f).eval a)) (SignType.sign ((p.map f).eval b)) v).1 B ∧
      ∀ c ∈ Set.Ioo a b, (p.map f).eval c = 0 → c ∈ B.map Prod.fst := by
  classical
  have hall : ∀ y ∈ Set.Ioo a b, RcfmRowAt f O y v := fun y hy q hq =>
    (rcfm_sign_const f fun h0 c hc =>
      hO q hq h0 c (Set.ordConnected_Ioo.uIcc_subset hy hx hc)).trans (h q hq)
  unfold rcfmGap
  by_cases hs : SignType.sign ((p.map f).eval a) * SignType.sign ((p.map f).eval b) = -1
  · rw [ite_eq_left hs]
    have h1 : (p.map f).eval a * (p.map f).eval b < 0 := by
      rwa [← sign_mul, sign_eq_neg_one_iff] at hs
    obtain ⟨c, hc, h0, h2, h3⟩ := rcfm_cross_sign hab hd h1
    obtain ⟨y, hy1, hy2⟩ := exists_between hc.1
    obtain ⟨z, hz1, hz2⟩ := exists_between hc.2
    refine ⟨[(c, Function.update v p 0,
      Function.update v p (SignType.sign ((p.map f).eval b)))], rfl, ?_, ?_⟩
    · exact .cons y hy1 hy2 ((hall y ⟨hy1, hy2.trans hc.2⟩).update (h2 y hy1 hy2))
        ((hall c hc).update (by rw [h0, sign_zero]))
        (.last z hz1 hz2 ((hall z ⟨hc.1.trans hz1, hz2⟩).update (h3 z hz1 hz2)))
    · intro d hd1 hd0
      refine List.mem_singleton.2 ?_
      rcases lt_trichotomy d c with h4 | h4 | h4
      · exact absurd h0 (rcfm_one_root hd hd1.1.le h4 hc.2.le hd0)
      · exact h4
      · exact absurd hd0 (rcfm_one_root hd hc.1.le h4 hd1.2.le h0)
  · rw [ite_eq_right hs]
    have h1 : ¬ (p.map f).eval a * (p.map f).eval b < 0 := by
      rwa [← sign_mul, sign_eq_neg_one_iff] at hs
    exact ⟨[], rfl, .last x hx.1 hx.2 (h.update (rcfm_gap_sign hd h1 hx)),
      fun c hc h0 => absurd (rcfm_crossing hd hc h0) h1⟩

/-- Step 5 is correct. -/
theorem rcfm_fill {hi lo : R} {v : RcfmRow K} {A : List (R × RcfmRow K × RcfmRow K)}
    (h : RcfmSamp (RcfmRowAt f O) (RcfmRowAt f (p :: O)) hi lo v A) :
    (∀ c ∈ Set.Ioo lo hi, c ∉ A.map Prod.fst → (derivative (p.map f)).eval c ≠ 0) →
    (∀ q ∈ O, 0 < q.natDegree → ∀ c ∈ Set.Ioo lo hi, c ∉ A.map Prod.fst →
      (q.map f).eval c ≠ 0) →
    ∃ B : List (R × RcfmRow K × RcfmRow K),
      (rcfmFill p (SignType.sign ((p.map f).eval hi)) (SignType.sign ((p.map f).eval lo)) v
        (A.map Prod.snd)).2 = B.map Prod.snd ∧
      RcfmSamp (RcfmRowAt f (p :: O)) (RcfmRowAt f (p :: O)) hi lo
        (rcfmFill p (SignType.sign ((p.map f).eval hi)) (SignType.sign ((p.map f).eval lo)) v
          (A.map Prod.snd)).1 B ∧
      (∀ c ∈ Set.Ioo lo hi, (p.map f).eval c = 0 → c ∈ B.map Prod.fst) ∧
      ∀ c ∈ A.map Prod.fst, c ∈ B.map Prod.fst := by
  induction h with
  | last x h1 h2 h =>
    intro hd hO
    obtain ⟨B, b1, b2, b3⟩ := rcfm_gap (h1.trans h2) (fun c hc => hd c hc List.not_mem_nil)
      (fun q hq h0 c hc => hO q hq h0 c hc List.not_mem_nil) ⟨h1, h2⟩ h
    exact ⟨B, b1, b2, b3, fun c hc => absurd hc List.not_mem_nil⟩
  | @cons lo v r u w A x h1 h2 h hr hA ih =>
    intro hd hO
    have hlr := h1.trans h2
    have hur : u p = SignType.sign ((p.map f).eval r) := (hr p List.mem_cons_self).symm
    have hn1 : ∀ c ∈ Set.Ioo lo r, c ∉ ((r, u, w) :: A).map Prod.fst := fun c hc hm => by
      rcases List.mem_cons.1 hm with h3 | h3
      · exact hc.2.ne h3
      · exact (hA.mem c h3).1.asymm hc.2
    have hn2 : ∀ c ∈ Set.Ioo r hi, c ∉ A.map Prod.fst → c ∉ ((r, u, w) :: A).map Prod.fst :=
      fun c hc hn hm => by
        rcases List.mem_cons.1 hm with h3 | h3
        · exact hc.1.ne' h3
        · exact hn h3
    obtain ⟨B₁, b1, b2, b3⟩ := rcfm_gap (p := p) hlr
      (fun c hc => hd c ⟨hc.1, hc.2.trans hA.lt⟩ (hn1 c hc))
      (fun q hq h0 c hc => hO q hq h0 c ⟨hc.1, hc.2.trans hA.lt⟩ (hn1 c hc)) ⟨h1, h2⟩ h
    obtain ⟨B₂, c1, c2, c3, c4⟩ := ih
      (fun c hc hn => hd c ⟨hlr.trans hc.1, hc.2⟩ (hn2 c hc hn))
      (fun q hq h0 c hc hn => hO q hq h0 c ⟨hlr.trans hc.1, hc.2⟩ (hn2 c hc hn))
    refine ⟨B₁ ++ (r, u, (rcfmFill p (SignType.sign ((p.map f).eval hi))
      (SignType.sign ((p.map f).eval r)) w (A.map Prod.snd)).1) :: B₂, ?_, ?_, ?_, ?_⟩
    · rw [List.map_cons, rcfmFill]
      simp only [hur]
      rw [b1, c1, List.map_append, List.map_cons]
    · rw [List.map_cons, rcfmFill]
      simp only [hur]
      exact b2.append hr c2
    · intro c hc h0
      rw [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
      rcases lt_trichotomy c r with h3 | h3 | h3
      · exact .inl (b3 c ⟨hc.1, h3⟩ h0)
      · exact .inr (.inl h3)
      · exact .inr (.inr (c3 c ⟨h3, hc.2⟩ h0))
    · intro c hc
      rw [List.map_append, List.map_cons, List.mem_append, List.mem_cons]
      rcases List.mem_cons.1 hc with h3 | h3
      · exact .inr (.inl h3)
      · exact .inr (.inr (c4 c h3))

end Steps

omit [IsRealClosed R] in
/-- For large `|x|` the sign comes from the leading coefficient. -/
theorem rcfm_ends {p : R[X]} (hp : p ≠ 0) : ∃ M : R, 0 < M ∧ (∀ x, p.eval x = 0 → |x| < M) ∧
    ∀ N, M ≤ N → SignType.sign (p.eval N) = SignType.sign p.leadingCoeff ∧
      SignType.sign (p.eval (-N)) = SignType.sign ((-1) ^ p.natDegree * p.leadingCoeff) := by
  obtain ⟨M, hM, h⟩ := rcfm_sign_large hp
  refine ⟨M, hM, fun x hx => ?_, fun N hN => ?_⟩
  · by_contra hc
    have h1 := h x (not_lt.1 hc)
    rw [hx, sign_zero, eq_comm, sign_eq_zero_iff] at h1
    have hx0 : x ≠ 0 := abs_pos.1 (hM.trans_le (not_lt.1 hc))
    exact (mul_ne_zero (pow_ne_zero _ hx0) (leadingCoeff_ne_zero.2 hp)) h1
  · have hN0 : 0 < N := hM.trans_le hN
    have h1 : 0 < N ^ p.natDegree := pow_pos hN0 _
    constructor
    · rw [h N (by rwa [abs_of_pos hN0]), sign_mul, sign_pos h1, one_mul]
    · rw [h (-N) (by rwa [abs_neg, abs_of_pos hN0]), neg_pow, mul_right_comm, sign_mul,
        sign_pos h1, mul_one]

variable [LinearOrder K]

/-- Steps 4, 5 and 6 are correct. -/
theorem rcfm_step {f : K →+* R} (hf : StrictMono f) {p : K[X]} {L : List K[X]}
    (hdeg : 0 < p.natDegree) {T : RcfmRow K × List (RcfmRow K × RcfmRow K)}
    (h : RcfmTab f (rcfmNext p L) T) : RcfmTab f L (rcfmStep p L T) := by
  classical
  obtain ⟨lo, hi, A, e, s, hr⟩ := h
  have hPd : (p.map f).natDegree ≠ 0 := by
    rw [natDegree_map]
    exact hdeg.ne'
  have hP : p.map f ≠ 0 := by
    intro h
    exact hPd (by rw [h, natDegree_zero])
  obtain ⟨M, hM, hM1, hM2⟩ := rcfm_ends hP
  have hlo := abs_nonneg lo
  have hhi := abs_nonneg hi
  obtain ⟨N, hN⟩ : ∃ N, N = M + |lo| + |hi| := ⟨_, rfl⟩
  have hMN : M ≤ N := by linarith
  have hloN : -N ≤ lo := by linarith [neg_abs_le lo]
  have hhiN : hi ≤ N := by linarith [le_abs_self hi]
  obtain ⟨hE1, hE2⟩ := hM2 N hMN
  rw [leadingCoeff_map, rcfm_sign_map hf] at hE1
  have hE3 : SignType.sign ((p.map f).eval (-N)) =
      SignType.sign ((-1) ^ p.natDegree * p.leadingCoeff) := by
    have h1 : (-1) ^ (p.map f).natDegree * (p.map f).leadingCoeff =
        f ((-1) ^ p.natDegree * p.leadingCoeff) := by
      rw [natDegree_map, leadingCoeff_map, map_mul, map_pow, map_neg, map_one]
    rw [hE2, h1, rcfm_sign_map hf]
  -- the known points
  let A₁ : List (R × RcfmRow K × RcfmRow K) :=
    (A.filter fun c => decide (RcfmKnown p L c.2.1)).map
      fun c => (c.1, rcfmPoint p L c.2.1, c.2.2)
  have s1 : RcfmSamp (RcfmRowAt f (rcfmOthers p L)) (RcfmRowAt f (p :: rcfmOthers p L)) N (-N)
      T.1 A₁ := by
    have a1 := s.filter (Q := fun r u => RcfmRowAt f (rcfmNext p L) r u ∧ RcfmKnown p L u)
      (fun c => decide (RcfmKnown p L c.2.1)) fun r u w hg h1 => ⟨h1, of_decide_eq_true hg⟩
    have a2 := a1.map (Q := RcfmRowAt f (p :: rcfmOthers p L)) (rcfmPoint p L)
      fun r u h1 => rcfm_point h1.1 h1.2
    exact a2.mono hhiN (fun x v h q hq => h q (List.mem_append_left _ hq)) (fun _ _ h => h) _ hloN
  have e1 : A₁.map Prod.snd =
      (T.2.filter fun c => decide (RcfmKnown p L c.1)).map fun c => (rcfmPoint p L c.1, c.2) := by
    rw [e, List.filter_map, List.map_map, List.map_map]
    rfl
  have k1 : ∀ q ∈ rcfmOthers p L, 0 < q.natDegree → ∀ c, (q.map f).eval c = 0 →
      c ∈ A₁.map Prod.fst := by
    intro q hq h0 c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ((hr c).2 ⟨q, List.mem_append_left _ hq, h0, hc⟩)
    have h1 := s.point d hd q (List.mem_append_left _ hq)
    rw [hc, sign_zero] at h1
    exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨d, List.mem_filter.2
      ⟨hd, decide_eq_true ⟨q, hq, h0, h1.symm⟩⟩, rfl⟩, rfl⟩
  have k2 : ∀ c, c ∉ A₁.map Prod.fst → (derivative (p.map f)).eval c ≠ 0 := by
    intro c hc h0
    have hd0 : derivative (p.map f) ≠ 0 := fun h1 =>
      hPd (derivative_eq_zero.1 h1)
    rw [derivative_map] at h0 hd0
    rcases Nat.eq_zero_or_pos (derivative p).natDegree with h1 | h1
    · obtain ⟨k, hk⟩ := natDegree_eq_zero.1 h1
      rw [← hk, Polynomial.map_C] at h0 hd0
      rw [eval_C] at h0
      exact hd0 (by rw [h0, C_0])
    · exact hc (k1 _ (List.mem_append_right _ (List.mem_singleton.2 rfl)) h1 c h0)
  obtain ⟨B, b1, b2, b3, b4⟩ := rcfm_fill s1 (fun c _ hc => k2 c hc)
    fun q hq h0 c _ hc h1 => hc (k1 q hq h0 c h1)
  rw [hE1, hE3, e1] at b1 b2
  refine ⟨-N, N, B.filter fun c => decide (∃ q ∈ L, 0 < q.natDegree ∧ c.2.1 q = 0), ?_, ?_, ?_⟩
  · simp only [rcfmStep]
    rw [b1, List.filter_map]
    rfl
  · have hsub : ∀ x v, RcfmRowAt f (p :: rcfmOthers p L) x v → RcfmRowAt f L x v := by
      intro x v h1 q hq
      by_cases hqp : q = p
      · exact h1 q (by rw [hqp]; exact List.mem_cons_self)
      · exact h1 q (List.mem_cons_of_mem _
          (rcfm_others_mem hqp hq))
    exact (b2.filter (Q := RcfmRowAt f (p :: rcfmOthers p L)) _ fun _ _ _ _ h1 => h1).mono le_rfl
      hsub hsub _ le_rfl
  · have hrow : ∀ c ∈ B, ∀ q ∈ L, SignType.sign ((q.map f).eval c.1) = c.2.1 q := by
      intro c hc q hq
      by_cases hqp : q = p
      · exact b2.point c hc q (by rw [hqp]; exact List.mem_cons_self)
      · exact b2.point c hc q (List.mem_cons_of_mem _
          (rcfm_others_mem hqp hq))
    intro x
    constructor
    · intro hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hc1, hc2⟩ := List.mem_filter.1 hc
      obtain ⟨q, hq, h0, h1⟩ := of_decide_eq_true hc2
      exact ⟨q, hq, h0, sign_eq_zero_iff.1 ((hrow c hc1 q hq).trans h1)⟩
    · rintro ⟨q, hq, h0, h1⟩
      have hx : x ∈ B.map Prod.fst := by
        by_cases hqp : q = p
        · rw [hqp] at h1
          exact b3 x (abs_lt.1 ((hM1 x h1).trans_le hMN)) h1
        · exact b4 x (k1 q (rcfm_others_mem hqp hq) h0 x h1)
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      have h2 := hrow c hc q hq
      rw [h1, sign_zero] at h2
      exact List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, decide_eq_true ⟨q, hq, h0, h2.symm⟩⟩, rfl⟩

omit [IsRealClosed R] in
/-- Step 1 is correct. -/
theorem rcfm_base {f : K →+* R} (hf : StrictMono f) {L : List K[X]}
    (h : ∀ q ∈ L, q.natDegree = 0) :
    RcfmTab f L (fun q => SignType.sign (q.coeff 0), []) := by
  refine ⟨-1, 1, [], rfl, .last 0 (neg_lt_zero.2 one_pos) one_pos fun q hq => ?_, fun x => ?_⟩
  · obtain ⟨c, rfl⟩ := natDegree_eq_zero.1 (h q hq)
    rw [Polynomial.map_C, eval_C, rcfm_sign_map hf]
    exact congrArg SignType.sign coeff_C_zero.symm
  · constructor
    · exact fun hx => absurd hx List.not_mem_nil
    · rintro ⟨q, hq, h0, -⟩
      exact absurd (h q hq) h0.ne'

attribute [local instance high] rcfmDegreesRel in
/-- The algorithm is correct, with the signs as functions of the polynomial. -/
theorem rcfm_rows {f : K →+* R} (hf : StrictMono f) (L : List K[X]) :
    RcfmTab f L (rcfmRows L) := by
  classical
  rw [rcfmRows]
  split_ifs with h
  · exact rcfm_step hf h.choose_spec.2.1 (rcfm_rows hf (rcfmNext h.choose L))
  · refine rcfm_base hf fun q hq => ?_
    by_contra h0
    obtain ⟨p, hp, h1⟩ := Finset.exists_max_image L.toFinset natDegree
      ⟨q, List.mem_toFinset.2 hq⟩
    exact h ⟨p, List.mem_toFinset.1 hp,
      (Nat.pos_of_ne_zero h0).trans_le (h1 q (List.mem_toFinset.2 hq)),
      fun t ht => h1 t (List.mem_toFinset.2 ht)⟩
termination_by ((L.map natDegree : List ℕ) : Multiset ℕ)
decreasing_by exact rcfm_next_lt h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2

omit [LinearOrder K] [IsStrictOrderedRing R] [IsRealClosed R] in
theorem rcfm_signs_eq {f : K →+* R} {L : List K[X]} {x : R} {v : RcfmRow K}
    (h : RcfmRowAt f L x v) : rcfmSigns (L.map (Polynomial.map f)) x = L.map v := by
  rw [rcfmSigns, List.map_map]
  exact List.map_congr_left fun q hq => h q hq

omit [LinearOrder K] in
/-- Between the points the rows hold on the full cells. -/
theorem rcfm_cells {f : K →+* R} {L : List K[X]} {hi lo : R} {v : RcfmRow K}
    {A : List (R × RcfmRow K × RcfmRow K)}
    (h : RcfmSamp (RcfmRowAt f L) (RcfmRowAt f L) hi lo v A) : ∀ lo' : WithBot R, lo' ≤ lo →
    (∀ q ∈ L, 0 < q.natDegree → ∀ c : R, lo' < c → c ∉ A.map Prod.fst → (q.map f).eval c ≠ 0) →
    RcfmCells (L.map (Polynomial.map f)) lo' (A.map Prod.fst) (L.map v)
      ((A.map Prod.snd).map fun c => (L.map c.1, L.map c.2)) := by
  induction h with
  | last x h1 h2 h =>
    intro lo' hl hq
    refine .last fun y hy => rcfm_signs_eq fun q hq1 => ?_
    refine (rcfm_sign_const f fun h0 c hc => hq q hq1 h0 c ?_ List.not_mem_nil).trans (h q hq1)
    rcases Set.mem_uIcc.1 hc with h3 | h3
    · exact hy.trans_le (WithBot.coe_le_coe.2 h3.1)
    · exact hl.trans_lt (WithBot.coe_lt_coe.2 (h1.trans_le h3.1))
  | @cons lo v r u w A x h1 h2 h hr hA ih =>
    intro lo' hl hq
    refine .cons (fun y hy hyr => rcfm_signs_eq fun q hq1 => ?_) (rcfm_signs_eq hr)
      (ih r le_rfl fun q hq1 h0 c hc hn => hq q hq1 h0 c ?_ fun hm => ?_)
    · have hc' : ∀ c ∈ Set.uIcc y x, lo' < (c : WithBot R) ∧ c < r := by
        intro c hc
        rcases Set.mem_uIcc.1 hc with h3 | h3
        · exact ⟨hy.trans_le (WithBot.coe_le_coe.2 h3.1), h3.2.trans_lt h2⟩
        · exact ⟨hl.trans_lt (WithBot.coe_lt_coe.2 (h1.trans_le h3.1)), h3.2.trans_lt hyr⟩
      refine (rcfm_sign_const f fun h0 c hc => hq q hq1 h0 c (hc' c hc).1 fun hm => ?_).trans
        (h q hq1)
      rcases List.mem_cons.1 hm with h3 | h3
      · exact (hc' c hc).2.ne h3
      · exact (hA.mem c h3).1.asymm (hc' c hc).2
    · exact (hl.trans_lt (WithBot.coe_lt_coe.2 (h1.trans h2))).trans hc
    · rcases List.mem_cons.1 hm with h3 | h3
      · exact (WithBot.coe_lt_coe.1 hc).ne' h3
      · exact hn h3

/-- The table of the algorithm over a subfield `K` is the sign table in the real closed field. -/
theorem rcfm_cohen_hormander_map {f : K →+* R} (hf : StrictMono f) (L : List K[X]) :
    RcfmIsSignTable (L.map (Polynomial.map f)) (rcfmCohenHormander L) := by
  obtain ⟨lo, hi, A, e, s, hr⟩ := rcfm_rows hf L
  refine ⟨A.map Prod.fst, s.sorted, fun x => ?_, ?_⟩
  · rw [hr x]
    constructor
    · rintro ⟨q, hq, h0, h1⟩
      exact ⟨q.map f, List.mem_map.2 ⟨q, hq, rfl⟩, by rwa [natDegree_map], h1⟩
    · rintro ⟨_, hq', h0, h1⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hq'
      exact ⟨q, hq, by rwa [natDegree_map] at h0, h1⟩
  · simp only [rcfmCohenHormander]
    rw [e]
    exact rcfm_cells s ⊥ bot_le fun q hq h0 c _ hn h1 => hn ((hr c).2 ⟨q, hq, h0, h1⟩)

/-- **Correctness of the algorithm.** "The algorithm stops, and it returns the sign table of `L`.
Each step uses only field operations on the coefficients and the signs of the results."

In Lean: `rcfmCohenHormander` is a total function, so the algorithm stops. The first part says that
it returns the sign table of a list over the real closed field `R`. The second part is for the last
sentence. If the coefficients are in an ordered field `K` with an embedding `f` into `R`, then the
algorithm runs in `K` alone, only with field operations and signs in `K`, and its result is the sign
table in `R`. -/
@[book "thm:rcfm-cohen-hormander"]
theorem rcfm_cohen_hormander (f : K →+* R) (hf : StrictMono f) :
    (∀ L : List R[X], RcfmIsSignTable L (rcfmCohenHormander L)) ∧
      ∀ L : List K[X], RcfmIsSignTable (L.map (Polynomial.map f)) (rcfmCohenHormander L) := by
  refine ⟨fun L => ?_, rcfm_cohen_hormander_map hf⟩
  have h := rcfm_cohen_hormander_map (f := RingHom.id R) strictMono_id L
  have e : Polynomial.map (RingHom.id R) = id := funext fun p => Polynomial.map_id
  rwa [e, List.map_id] at h

end Correct

end Math3.F8
