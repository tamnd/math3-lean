/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Lasker
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.Basic
import Math3.A7.Ch01PrimeSpectrum

/-!
# A7 Chapter 4: Primary decomposition

The statements of Chapter 4 of A7 Commutative Algebra. A primary ideal is Mathlib's
`Ideal.IsPrimary`, and an ideal `q` is `p`-primary when `q.IsPrimary` and `q.radical = p`. The
quotient `(q : x)` is `q.colon {x}`. A primary decomposition of an ideal `I` is a finite set `t` of
primary ideals whose intersection `t.inf id` is `I`.

All numbered definitions and statements of the chapter are stated here.
-/

namespace Math3.A7

open PrimeSpectrum Submodule

universe u v w

variable {A : Type u} [CommRing A]

/-! ### Primary ideals -/

/-- An ideal `q` is `p`-primary: it is primary, and its radical is `p`. -/
def PdecPrimaryTo (p q : Ideal A) : Prop := q.IsPrimary ∧ q.radical = p

/-- **Lemma (quotients of a primary ideal).** Let `q` be `p`-primary and `x` an element of `A`. If
`x ∈ q`, then `(q : x) = A`. If `x ∉ q`, then `(q : x)` is `p`-primary. If `x ∉ p`, then
`(q : x) = q`. -/
@[book "lem:pdec-colon-primary"]
theorem pdec_colon_primary {p q : Ideal A} (hq : PdecPrimaryTo p q) (x : A) :
    ((x ∈ q → q.colon {x} = ⊤) ∧ (x ∉ q → PdecPrimaryTo p (q.colon {x}))) ∧
      (x ∉ p → q.colon {x} = q) := by
  obtain ⟨hq, rfl⟩ := hq
  have hq' := Ideal.isPrimary_iff.mp hq
  refine ⟨⟨fun hx => ?_, fun hx => ?_⟩, fun hx => ?_⟩
  · rw [Ideal.eq_top_iff_one, mem_colon_singleton, one_smul]
    exact hx
  · have hr : (q.colon {x}).radical = q.radical := by
      rw [hq.radical_colon_singleton_of_notMem hx, Submodule.colon_univ]
    refine ⟨Ideal.isPrimary_iff.mpr ⟨fun h => hx ?_, fun {a b} hab => ?_⟩, hr⟩
    · simpa using (Ideal.eq_top_iff_one _).mp h
    · rw [hr]
      rw [mem_colon_singleton, smul_eq_mul] at hab ⊢
      exact hq'.2 (by rwa [mul_right_comm] at hab)
  · ext a
    rw [mem_colon_singleton, smul_eq_mul]
    exact ⟨fun h => (hq'.2 h).resolve_right hx, fun h => q.mul_mem_right x h⟩

/-- **Lemma (primary ideals with one radical).** If `q₁, ..., qᵣ` are `p`-primary, then so is their
intersection. -/
@[book "lem:pdec-intersection"]
theorem pdec_intersection {ι : Type v} [Finite ι] [Nonempty ι] {p : Ideal A} {q : ι → Ideal A}
    (hq : ∀ i, PdecPrimaryTo p (q i)) : PdecPrimaryTo p (⨅ i, q i) := by
  have := Fintype.ofFinite ι
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h : ∀ ⦃j⦄, j ∈ Finset.univ → (q j).radical = (q i).radical := fun j _ => by
    rw [(hq j).2, (hq i).2]
  rw [← Finset.inf_univ_eq_iInf]
  exact ⟨Ideal.isPrimary_finsetInf (Finset.mem_univ i) (fun j _ => (hq j).1) h,
    (Ideal.radical_finset_inf (Finset.mem_univ i) h).trans (hq i).2⟩

/-- **Proposition (a maximal radical gives a primary ideal).** An ideal whose radical `m` is a
maximal ideal is `m`-primary. In particular every power `mⁿ`, `n ≥ 1`, of a maximal ideal is
`m`-primary. -/
@[book "prop:pdec-maximal-radical"]
theorem pdec_maximal_radical {m : Ideal A} (hm : m.IsMaximal) :
    (∀ q : Ideal A, q.radical = m → PdecPrimaryTo m q) ∧
      ∀ n, 1 ≤ n → PdecPrimaryTo m (m ^ n) := by
  have h : ∀ q : Ideal A, q.radical = m → PdecPrimaryTo m q := fun q hq =>
    ⟨Ideal.isPrimary_of_isMaximal_radical (hq ▸ hm), hq⟩
  refine ⟨h, fun n hn => h _ ?_⟩
  rw [Ideal.radical_pow m (by lia), hm.isPrime.radical]

/-! ### A square that is not primary -/

section Cone

open MvPolynomial

variable (k : Type u) [Field k]

/-- The ring `k[x, y, z] / (xy - z²)`. -/
abbrev PdecCone : Type u :=
  MvPolynomial (Fin 3) k ⧸ Ideal.span {(X 0 * X 1 - X 2 ^ 2 : MvPolynomial (Fin 3) k)}

variable {k}

/-- The classes of `x`, `y` and `z` in `k[x, y, z] / (xy - z²)`. -/
noncomputable def pdecVar (i : Fin 3) : PdecCone k := Ideal.Quotient.mk _ (X i)

private theorem pdec_rel : (pdecVar 0 * pdecVar 1 : PdecCone k) = pdecVar 2 ^ 2 := by
  rw [← sub_eq_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

/-- The map to a `k`-algebra `R` that is given by values `a` with `a 0 * a 1 = a 2 ^ 2`. -/
private noncomputable def pdecEval {R : Type u} [CommRing R] [Algebra k R] (a : Fin 3 → R)
    (h : a 0 * a 1 = a 2 ^ 2) : PdecCone k →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (aeval a) fun x hx => by
    have : Ideal.span {(X 0 * X 1 - X 2 ^ 2 : MvPolynomial (Fin 3) k)} ≤
        RingHom.ker (aeval (R := k) a) := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simp [h]
    exact this hx

private theorem pdecEval_var {R : Type u} [CommRing R] [Algebra k R] (a : Fin 3 → R)
    (h : a 0 * a 1 = a 2 ^ 2) (i : Fin 3) : pdecEval (k := k) a h (pdecVar i) = a i := by
  change aeval a (X i) = a i
  simp

/-- Every element is `α(y) + β(y) z + c x` with polynomials `α` and `β` in one variable. -/
private theorem pdec_normal (f : PdecCone k) : ∃ (α β : Polynomial k) (c : PdecCone k),
    f = Polynomial.aeval (pdecVar 1) α + Polynomial.aeval (pdecVar 1) β * pdecVar 2 +
      c * pdecVar 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Polynomial.C a, 0, 0, ?_⟩
    rw [Polynomial.aeval_C, map_zero, zero_mul, zero_mul, add_zero, add_zero]
    rfl
  | add f g hf hg =>
    obtain ⟨a, b, c, hf⟩ := hf
    obtain ⟨a', b', c', hg⟩ := hg
    refine ⟨a + a', b + b', c + c', ?_⟩
    rw [map_add, map_add, map_add, hf, hg]
    ring
  | mul_X f i hf =>
    obtain ⟨a, b, c, hf⟩ := hf
    have hX : Ideal.Quotient.mk _ (f * X i) = Ideal.Quotient.mk _ f * (pdecVar i : PdecCone k) :=
      map_mul _ _ _
    rw [hX, hf]
    fin_cases i
    · refine ⟨0, 0, Polynomial.aeval (pdecVar 1) a +
        Polynomial.aeval (pdecVar 1) b * pdecVar 2 + c * pdecVar 0, ?_⟩
      simp
    · refine ⟨a * Polynomial.X, b * Polynomial.X, c * pdecVar 1, ?_⟩
      simp only [map_mul, Polynomial.aeval_X, Fin.mk_one]
      ring
    · refine ⟨0, a, Polynomial.aeval (pdecVar 1) b * pdecVar 1 + c * pdecVar 2, ?_⟩
      simp only [map_zero, Fin.reduceFinMk]
      linear_combination -Polynomial.aeval (pdecVar 1) b * pdec_rel (k := k)

/-- The map to `k[y][ε]` with `x ↦ 0`, `y ↦ y` and `z ↦ ε`. Its kernel is `(x)`. -/
private noncomputable def pdecPsi : PdecCone k →ₐ[k] DualNumber (Polynomial k) :=
  pdecEval ![0, TrivSqZeroExt.inl Polynomial.X, DualNumber.eps] (by simp [sq])

private theorem pdecPsi_normal (α β : Polynomial k) (c : PdecCone k) :
    pdecPsi (Polynomial.aeval (pdecVar 1) α + Polynomial.aeval (pdecVar 1) β * pdecVar 2 +
      c * pdecVar 0) = TrivSqZeroExt.inl α + TrivSqZeroExt.inr β := by
  have h0 : pdecPsi (pdecVar 0 : PdecCone k) = 0 := pdecEval_var _ _ 0
  have h1 : pdecPsi (pdecVar 1 : PdecCone k) = TrivSqZeroExt.inl Polynomial.X :=
    pdecEval_var _ _ 1
  have h2 : pdecPsi (pdecVar 2 : PdecCone k) = DualNumber.eps := pdecEval_var _ _ 2
  have h : ∀ γ : Polynomial k, Polynomial.aeval (TrivSqZeroExt.inl Polynomial.X :
      DualNumber (Polynomial k)) γ = TrivSqZeroExt.inl γ := by
    intro γ
    have := Polynomial.aeval_algHom_apply
      (TrivSqZeroExt.inlAlgHom k (Polynomial k) (Polynomial k)) Polynomial.X γ
    simpa using this
  rw [map_add, map_add, map_mul, map_mul, ← Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_algHom_apply, h0, h1, h2, h, h, mul_zero, add_zero]
  ext <;> simp

private theorem pdec_mem_x (f : PdecCone k) :
    f ∈ Ideal.span {(pdecVar 0 : PdecCone k)} ↔ pdecPsi f = 0 := by
  obtain ⟨α, β, c, rfl⟩ := pdec_normal f
  rw [pdecPsi_normal]
  constructor
  · intro h
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp h
    rw [← pdecPsi_normal α β c, ← hd, map_mul,
      show pdecPsi (pdecVar 0 : PdecCone k) = 0 from pdecEval_var _ _ 0, mul_zero]
  · intro h
    have h1 : α = 0 := by simpa using congrArg TrivSqZeroExt.fst h
    have h2 : β = 0 := by simpa using congrArg TrivSqZeroExt.snd h
    rw [h1, h2, map_zero, zero_mul, zero_add, zero_add]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

/-- The ideal `(x, z)`. -/
noncomputable def pdecP (k : Type u) [Field k] : Ideal (PdecCone k) :=
  Ideal.span {pdecVar 0, pdecVar 2}

/-- The ideal `(x, y, z)`. -/
noncomputable def pdecM (k : Type u) [Field k] : Ideal (PdecCone k) :=
  Ideal.span {pdecVar 0, pdecVar 1, pdecVar 2}

private theorem pdec_mem_p (f : PdecCone k) : f ∈ pdecP k ↔ (pdecPsi f).fst = 0 := by
  constructor
  · intro h
    have : pdecP k ≤ RingHom.ker ((TrivSqZeroExt.fstHom (Polynomial k) (Polynomial k)
        (Polynomial k)).toRingHom.comp (pdecPsi (k := k)).toRingHom) := by
      rw [pdecP, Ideal.span_le]
      rintro _ (rfl | rfl)
      · change (pdecPsi (pdecVar 0 : PdecCone k)).fst = 0
        rw [show pdecPsi (pdecVar 0 : PdecCone k) = 0 from pdecEval_var _ _ 0]
        rfl
      · change (pdecPsi (pdecVar 2 : PdecCone k)).fst = 0
        rw [show pdecPsi (pdecVar 2 : PdecCone k) = DualNumber.eps from pdecEval_var _ _ 2]
        simp
    exact this h
  · obtain ⟨α, β, c, rfl⟩ := pdec_normal f
    rw [pdecPsi_normal]
    intro h
    have h1 : α = 0 := by simpa using h
    rw [h1, map_zero, zero_add]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-- The map to `k[ε]` with `x ↦ ε`, `y ↦ 0` and `z ↦ 0`. -/
private noncomputable def pdecTheta : PdecCone k →ₐ[k] DualNumber k :=
  pdecEval ![DualNumber.eps, 0, 0] (by simp)

private theorem pdec_theta_m {f : PdecCone k} (h : f ∈ pdecM k) : (pdecTheta f).fst = 0 := by
  have : pdecM k ≤ RingHom.ker ((TrivSqZeroExt.fstHom k k k).toRingHom.comp
      (pdecTheta (k := k)).toRingHom) := by
    rw [pdecM, Ideal.span_le]
    rintro _ (rfl | rfl | rfl)
    · change (pdecTheta (pdecVar 0 : PdecCone k)).fst = 0
      rw [show pdecTheta (pdecVar 0 : PdecCone k) = DualNumber.eps from pdecEval_var _ _ 0]
      simp
    · change (pdecTheta (pdecVar 1 : PdecCone k)).fst = 0
      rw [show pdecTheta (pdecVar 1 : PdecCone k) = 0 from pdecEval_var _ _ 1]
      rfl
    · change (pdecTheta (pdecVar 2 : PdecCone k)).fst = 0
      rw [show pdecTheta (pdecVar 2 : PdecCone k) = 0 from pdecEval_var _ _ 2]
      rfl
  exact this h

private theorem pdec_mem_m (f : PdecCone k) : f ∈ pdecM k ↔ (pdecTheta f).fst = 0 := by
  refine ⟨pdec_theta_m, fun h => ?_⟩
  obtain ⟨α, β, c, rfl⟩ := pdec_normal f
  have hx : (pdecVar 0 : PdecCone k) ∈ pdecM k := Ideal.subset_span (by simp)
  have hy : (pdecVar 1 : PdecCone k) ∈ pdecM k := Ideal.subset_span (by simp)
  have hz : (pdecVar 2 : PdecCone k) ∈ pdecM k := Ideal.subset_span (by simp)
  refine Ideal.add_mem _ (Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ hz))
    (Ideal.mul_mem_left _ _ hx)
  have hα : α = Polynomial.X * α.divX + Polynomial.C (α.coeff 0) :=
    (Polynomial.X_mul_divX_add α).symm
  have h1 : Polynomial.aeval (pdecVar 1 : PdecCone k) α =
      pdecVar 1 * Polynomial.aeval (pdecVar 1) α.divX + algebraMap k _ (α.coeff 0) := by
    conv_lhs => rw [hα]
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  have h2 := h
  rw [map_add, map_add, h1, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_add,
    pdec_theta_m (Ideal.mul_mem_left _ _ hz), pdec_theta_m (Ideal.mul_mem_left _ _ hx), map_add,
    TrivSqZeroExt.fst_add, pdec_theta_m (Ideal.mul_mem_right _ _ hy), AlgHom.commutes] at h2
  have h3 : α.coeff 0 = 0 := by simpa [TrivSqZeroExt.algebraMap_eq_inl] using h2
  rw [h1, h3, map_zero, add_zero]
  exact Ideal.mul_mem_right _ _ hy

private theorem pdec_theta_sq {f : PdecCone k} (h : f ∈ pdecM k ^ 2) : pdecTheta f = 0 := by
  have : pdecM k ^ 2 ≤ RingHom.ker (pdecTheta (k := k)).toRingHom := by
    rw [sq (pdecM k), Ideal.mul_le]
    intro a ha b hb
    have ha := pdec_theta_m ha
    have hb := pdec_theta_m hb
    change pdecTheta (a * b) = 0
    rw [map_mul]
    ext <;> simp [ha, hb]
  exact this h

private theorem pdec_p_sq :
    pdecP k ^ 2 = Ideal.span {(pdecVar 0 : PdecCone k)} ⊓ pdecM k ^ 2 := by
  have hx : (pdecVar 0 : PdecCone k) ∈ pdecP k := Ideal.subset_span (by simp)
  have hz : (pdecVar 2 : PdecCone k) ∈ pdecP k := Ideal.subset_span (by simp)
  have hsub : pdecP k ≤ pdecM k := by
    rw [pdecP, pdecM]
    exact Ideal.span_mono (by grind)
  have hxm : ∀ a ∈ pdecM k, a * pdecVar 0 ∈ pdecP k ^ 2 := by
    intro a ha
    rw [pdecM] at ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      rw [sq (pdecP k)]
      rcases ha with rfl | rfl | rfl
      · exact Ideal.mul_mem_mul hx hx
      · have h1 : (pdecVar 1 * pdecVar 0 : PdecCone k) = pdecVar 2 * pdecVar 2 := by
          rw [mul_comm, pdec_rel, sq]
        exact h1 ▸ Ideal.mul_mem_mul hz hz
      · exact Ideal.mul_mem_mul hz hx
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact Ideal.add_mem _ ha hb
    | smul c a _ ha => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ ha
  refine le_antisymm (le_inf ?_ (Ideal.pow_right_mono hsub 2)) ?_
  · have hz2 : (pdecVar 2 * pdecVar 2 : PdecCone k) ∈ Ideal.span {(pdecVar 0 : PdecCone k)} := by
      rw [← sq, ← pdec_rel]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    rw [sq (pdecP k), pdecP, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | rfl
    · exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · rcases hb with rfl | rfl
      · exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
      · exact hz2
  · rintro f ⟨hf, hf'⟩
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hf
    refine hxm a ((pdec_mem_m a).mpr ?_)
    have h := pdec_theta_sq hf'
    rw [map_mul, show pdecTheta (pdecVar 0 : PdecCone k) = DualNumber.eps from
      pdecEval_var _ _ 0] at h
    simpa using congrArg TrivSqZeroExt.snd h

/-- **Proposition (a square that is not primary).** In `A = k[x, y, z] / (xy - z²)` let
`p = (x, z)` and `m = (x, y, z)`. The ideal `p` is prime, and `m` is maximal. The ideal `p²` is not
primary. It is `(x) ∩ m²`, where `(x)` is `p`-primary and `m²` is `m`-primary. -/
@[book "prop:pdec-power-not-primary"]
theorem pdec_power_not_primary (k : Type u) [Field k] :
    ((pdecP k).IsPrime ∧ (pdecM k).IsMaximal) ∧ ¬ (pdecP k ^ 2).IsPrimary ∧
      pdecP k ^ 2 = Ideal.span {(pdecVar 0 : PdecCone k)} ⊓ pdecM k ^ 2 ∧
        PdecPrimaryTo (pdecP k) (Ideal.span {(pdecVar 0 : PdecCone k)}) ∧
          PdecPrimaryTo (pdecM k) (pdecM k ^ 2) := by
  have hp : (pdecP k).IsPrime := by
    refine Ideal.isPrime_iff.mpr ⟨fun h => ?_, fun {a b} hab => ?_⟩
    · have := (pdec_mem_p (1 : PdecCone k)).mp (h ▸ trivial)
      simp at this
    · rw [pdec_mem_p, map_mul, TrivSqZeroExt.fst_mul] at hab
      simpa only [pdec_mem_p] using mul_eq_zero.mp hab
  have hm : (pdecM k).IsMaximal := by
    have h : pdecM k = RingHom.ker ((TrivSqZeroExt.fstHom k k k).toRingHom.comp
        (pdecTheta (k := k)).toRingHom) := Ideal.ext pdec_mem_m
    rw [h]
    refine RingHom.ker_isMaximal_of_surjective _ fun a => ⟨algebraMap k _ a, ?_⟩
    change (pdecTheta (algebraMap k (PdecCone k) a)).fst = a
    rw [AlgHom.commutes]
    simp [TrivSqZeroExt.algebraMap_eq_inl]
  have hxP : (pdecVar 0 : PdecCone k) ∈ pdecP k := Ideal.subset_span (by simp)
  have hrad : (Ideal.span {(pdecVar 0 : PdecCone k)}).radical = pdecP k := by
    refine le_antisymm ?_ ?_
    · rw [hp.radical_le_iff, Ideal.span_singleton_le_iff_mem]
      exact hxP
    · rw [pdecP, Ideal.span_le]
      rintro _ (rfl | rfl)
      · exact Ideal.le_radical (Ideal.mem_span_singleton_self _)
      · refine ⟨2, ?_⟩
        rw [← pdec_rel]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  refine ⟨⟨hp, hm⟩, fun h => ?_, pdec_p_sq, ⟨Ideal.isPrimary_iff.mpr ⟨fun h => ?_, ?_⟩, hrad⟩,
    (pdec_maximal_radical hm).2 2 (by lia)⟩
  · have hz : (pdecVar 2 : PdecCone k) ∈ pdecP k := Ideal.subset_span (by simp)
    have h1 : (pdecVar 0 * pdecVar 1 : PdecCone k) ∈ pdecP k ^ 2 :=
      pdec_rel (k := k) ▸ Ideal.pow_mem_pow hz 2
    rcases (Ideal.isPrimary_iff.mp h).2 h1 with h2 | h2
    · have h3 := pdec_theta_sq (pdec_p_sq (k := k) ▸ h2).2
      rw [show pdecTheta (pdecVar 0 : PdecCone k) = DualNumber.eps from pdecEval_var _ _ 0] at h3
      simpa using congrArg TrivSqZeroExt.snd h3
    · rw [Ideal.radical_pow _ two_ne_zero, hp.radical, pdec_mem_p,
        show pdecPsi (pdecVar 1 : PdecCone k) = TrivSqZeroExt.inl Polynomial.X from
          pdecEval_var _ _ 1] at h2
      simp at h2
  · exact hp.ne_top (top_le_iff.mp (h ▸ (Ideal.span_singleton_le_iff_mem _).mpr hxP))
  · intro a b hab
    rw [hrad, or_iff_not_imp_right]
    intro hb
    rw [pdec_mem_p] at hb
    rw [pdec_mem_x, map_mul] at hab
    rw [pdec_mem_x]
    have h1 : (pdecPsi a).fst = 0 := by
      simpa [hb] using congrArg TrivSqZeroExt.fst hab
    have h2 : (pdecPsi a).snd = 0 := by
      simpa [hb, h1] using congrArg TrivSqZeroExt.snd hab
    exact TrivSqZeroExt.ext h1 h2

end Cone

/-! ### Symbolic powers -/

/-- The `n`-th symbolic power of a prime `p`: the set of the `a` such that `s a ∈ pⁿ` for some `s`
not in `p`. -/
@[book "def:pdec-symbolic-power"]
def pdecSymbolicPower (p : Ideal A) [hp : p.IsPrime] (n : ℕ) : Ideal A where
  carrier := {a | ∃ s ∉ p, s * a ∈ p ^ n}
  zero_mem' := ⟨1, fun h => hp.ne_top ((Ideal.eq_top_iff_one p).mpr h), by simp⟩
  add_mem' := by
    rintro a b ⟨s, hs, ha⟩ ⟨t, ht, hb⟩
    refine ⟨s * t, hp.mul_notMem hs ht, ?_⟩
    rw [show s * t * (a + b) = t * (s * a) + s * (t * b) by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ hb)
  smul_mem' := by
    rintro c a ⟨s, hs, ha⟩
    refine ⟨s, hs, ?_⟩
    rw [smul_eq_mul, mul_left_comm]
    exact Ideal.mul_mem_left _ _ ha

/-- **Proposition (the symbolic power is primary).** The symbolic power `p⁽ⁿ⁾`, `n ≥ 1`, is
`p`-primary, and it is the smallest `p`-primary ideal that contains `pⁿ`. So `p⁽ⁿ⁾ = pⁿ` exactly
when `pⁿ` is primary. -/
@[book "prop:pdec-symbolic"]
theorem pdec_symbolic (p : Ideal A) [hp : p.IsPrime] {n : ℕ} (hn : 1 ≤ n) :
    IsLeast {q : Ideal A | PdecPrimaryTo p q ∧ p ^ n ≤ q} (pdecSymbolicPower p n) ∧
      (pdecSymbolicPower p n = p ^ n ↔ (p ^ n).IsPrimary) := by
  have hle : p ^ n ≤ pdecSymbolicPower p n := fun a ha =>
    ⟨1, fun h => hp.ne_top ((Ideal.eq_top_iff_one p).mpr h), by rwa [one_mul]⟩
  have hsub : pdecSymbolicPower p n ≤ p := by
    rintro a ⟨s, hs, ha⟩
    exact (hp.mem_or_mem (Ideal.pow_le_self (by lia) ha)).resolve_left hs
  have hrad : (pdecSymbolicPower p n).radical = p := by
    refine le_antisymm (hp.radical_le_iff.mpr hsub) ?_
    calc p = (p ^ n).radical := by rw [Ideal.radical_pow p (by lia), hp.radical]
      _ ≤ _ := Ideal.radical_mono hle
  have hprim : PdecPrimaryTo p (pdecSymbolicPower p n) := by
    refine ⟨Ideal.isPrimary_iff.mpr
      ⟨fun h => hp.ne_top (top_le_iff.mp (h ▸ hsub)), fun {a b} hab => ?_⟩, hrad⟩
    rw [hrad, or_iff_not_imp_right]
    intro hb
    obtain ⟨s, hs, h⟩ := hab
    exact ⟨s * b, hp.mul_notMem hs hb, by rwa [show s * b * a = s * (a * b) by ring]⟩
  have hleast : ∀ q : Ideal A, PdecPrimaryTo p q → p ^ n ≤ q → pdecSymbolicPower p n ≤ q := by
    rintro q ⟨hq, hq'⟩ h a ⟨s, hs, ha⟩
    rw [mul_comm] at ha
    exact ((Ideal.isPrimary_iff.mp hq).2 (h ha)).resolve_right (hq' ▸ hs)
  refine ⟨⟨⟨hprim, hle⟩, fun q hq => hleast q hq.1 hq.2⟩, fun h => h ▸ hprim.1, fun h => ?_⟩
  refine le_antisymm (hleast _ ⟨h, ?_⟩ le_rfl) hle
  rw [Ideal.radical_pow p (by lia), hp.radical]

/-! ### Minimal primary decompositions -/

open Classical in
/-- A minimal primary decomposition of an ideal `I`: an expression of `I` as an intersection of
finitely many primary ideals such that their radicals are distinct, and none of them contains the
intersection of the others.

In Lean: Mathlib's `Submodule.IsMinimalPrimaryDecomposition` for a finite set `t` of ideals. Its
conditions are spelled out in `pdec_minimal_iff`. -/
@[book "def:pdec-minimal-decomposition"]
abbrev PdecMinimalDecomposition (I : Ideal A) (t : Finset (Ideal A)) : Prop :=
  I.IsMinimalPrimaryDecomposition t

/-- The conditions of a minimal primary decomposition. -/
theorem pdec_minimal_iff (I : Ideal A) (t : Finset (Ideal A)) :
    PdecMinimalDecomposition I t ↔ ((I = ⨅ q ∈ t, q) ∧ ∀ q ∈ t, q.IsPrimary) ∧
      Set.InjOn Ideal.radical (t : Set (Ideal A)) ∧
        ∀ q ∈ t, ¬ (⨅ r ∈ t, ⨅ _ : r ≠ q, r) ≤ q := by
  classical
  have h1 : t.inf id = ⨅ q ∈ t, q := Finset.inf_eq_iInf t id
  have h2 : ∀ q, (t.erase q).inf id = ⨅ r ∈ t, ⨅ _ : r ≠ q, r := by
    intro q
    rw [Finset.inf_eq_iInf]
    simp only [Finset.mem_erase, iInf_and, id]
    refine iInf_congr fun r => ?_
    rw [iInf_comm]
  constructor
  · intro h
    refine ⟨⟨by rw [← h1, h.inf_eq], fun q hq => h.primary hq⟩, ?_, fun q hq => ?_⟩
    · have := h.injOn
      simpa only [Submodule.colon_univ] using this
    · rw [← h2]
      convert h.minimal hq
  · rintro ⟨⟨h3, h4⟩, h5, h6⟩
    refine ⟨by rw [h1, h3], fun q hq => h4 q hq, ?_, fun q hq => ?_⟩
    · refine Set.injOn_iff_pairwise_ne.mp ?_
      simpa only [Submodule.colon_univ] using h5
    · have := h6 q hq
      rw [← h2] at this
      convert this

/-- **Proposition (minimal decompositions exist).** In a Noetherian ring every ideal has a minimal
primary decomposition.

In Lean: for `I = A` the decomposition is the empty one. -/
@[book "prop:pdec-minimal-exists"]
theorem pdec_minimal_exists [IsNoetherianRing A] (I : Ideal A) :
    ∃ t : Finset (Ideal A), PdecMinimalDecomposition I t := by
  obtain ⟨t, ht⟩ := (Submodule.isLasker A A).exists_isMinimalPrimaryDecomposition I
  exact ⟨t, by convert ht⟩

private theorem pdec_image_radical {I : Ideal A} {t : Finset (Ideal A)}
    (ht : PdecMinimalDecomposition I t) :
    Ideal.radical '' (t : Set (Ideal A)) =
      {p | p.IsPrime ∧ ∃ x : A, p = (I.colon {x}).radical} := by
  have h := ht.image_radical_eq_associated_primes
  simp only [Submodule.colon_univ] at h
  rw [show (Ideal.radical '' (t : Set (Ideal A))) = I.associatedPrimes from h]
  ext p
  exact Submodule.isAssociatedPrime_def

/-- **The first uniqueness theorem.** Let `I = q₁ ∩ ⋯ ∩ qᵣ` be a minimal primary decomposition. The
radicals of the `qᵢ` are exactly the prime ideals among the ideals `rad(I : x)` for `x` in `A`. So
their set, and the number `r`, depend only on `I`. -/
@[book "thm:pdec-first-uniqueness"]
theorem pdec_first_uniqueness {I : Ideal A} {t : Finset (Ideal A)}
    (ht : PdecMinimalDecomposition I t) :
    Ideal.radical '' (t : Set (Ideal A)) =
        {p | p.IsPrime ∧ ∃ x : A, p = (I.colon {x}).radical} ∧
      ∀ t' : Finset (Ideal A), PdecMinimalDecomposition I t' →
        Ideal.radical '' (t' : Set (Ideal A)) = Ideal.radical '' (t : Set (Ideal A)) ∧
          t'.card = t.card := by
  classical
  refine ⟨pdec_image_radical ht, fun t' ht' => ?_⟩
  have h : Ideal.radical '' (t' : Set (Ideal A)) = Ideal.radical '' (t : Set (Ideal A)) := by
    rw [pdec_image_radical ht, pdec_image_radical ht']
  refine ⟨h, ?_⟩
  rw [← Finset.card_image_of_injOn ((pdec_minimal_iff I t).mp ht).2.1,
    ← Finset.card_image_of_injOn ((pdec_minimal_iff I t').mp ht').2.1]
  congr 1
  exact Finset.coe_injective (by simpa using h)

/-! ### Associated primes -/

section Associated

variable (A) (M : Type v) [AddCommGroup M] [Module A M]

/-- The set `Ass M` of the associated primes of a module `M`: the primes of the form `Ann(x)` for
an `x` in `M`.

In Lean: Mathlib's `associatedPrimes A M` asks for the radical of `Ann(x)`. For a Noetherian ring
the two sets are the same, by `pdec_ass_eq`. -/
@[book "def:pdec-associated-prime"]
def pdecAss : Set (Ideal A) := {p | p.IsPrime ∧ ∃ x : M, ∀ a, a ∈ p ↔ a • x = 0}

/-- For a Noetherian ring the associated primes of the book are those of Mathlib. -/
theorem pdec_ass_eq [IsNoetherianRing A] : pdecAss A M = associatedPrimes A M := by
  ext p
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff]
  simp only [pdecAss, Set.mem_ofPred_eq, SetLike.ext_iff, mem_colon_singleton, mem_bot]

variable {A M}

/-- **Proposition (associated primes exist).** Let `A` be Noetherian and `M` a module. Every
maximal element of the set of the ideals `Ann(x)` with `x ≠ 0` is prime. So if `M ≠ 0`, then
`Ass M` is not empty, and every `Ann(x)` with `x ≠ 0` lies in an associated prime. -/
@[book "prop:pdec-ass-nonempty"]
theorem pdec_ass_nonempty [IsNoetherianRing A] :
    (∀ p : Ideal A, Maximal (fun I : Ideal A => ∃ x : M, x ≠ 0 ∧ ∀ a, a ∈ I ↔ a • x = 0) p →
      p.IsPrime) ∧ (Nontrivial M → (pdecAss A M).Nonempty) ∧
        ∀ x : M, x ≠ 0 → ∃ p ∈ pdecAss A M, ∀ a : A, a • x = 0 → a ∈ p := by
  refine ⟨?_, fun _ => pdec_ass_eq A M ▸ associatedPrimes.nonempty A M, fun x hx => ?_⟩
  · rintro p ⟨⟨x, hx, hp⟩, hmax⟩
    refine Ideal.isPrime_iff.mpr ⟨fun h => hx ?_, fun {a b} hab => ?_⟩
    · simpa using (hp 1).mp (h ▸ trivial)
    · rw [or_iff_not_imp_right]
      intro hb
      rw [hp] at hb hab
      let J : Ideal A := LinearMap.ker (LinearMap.toSpanSingleton A M (b • x))
      have hJ : ∀ c, c ∈ J ↔ c • b • x = 0 := fun c => Iff.rfl
      have hle : p ≤ J := fun c hc => by
        rw [hJ, smul_comm, (hp c).mp hc, smul_zero]
      exact hmax ⟨b • x, hb, hJ⟩ hle ((hJ a).mpr (by rwa [mul_smul] at hab))
  · obtain ⟨p, hp, h⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A x hx
    exact ⟨p, pdec_ass_eq A M ▸ hp, fun a ha => h (mem_colon_singleton.mpr ha)⟩

/-- **Theorem (zero divisors and associated primes).** Let `A` be Noetherian and `M` a module. The
set of the zero divisors on `M` is the union of the associated primes of `M`. -/
@[book "thm:pdec-zero-divisors"]
theorem pdec_zero_divisors [IsNoetherianRing A] :
    {a : A | ∃ x : M, x ≠ 0 ∧ a • x = 0} = ⋃ p ∈ pdecAss A M, (p : Set A) := by
  rw [pdec_ass_eq, biUnion_associatedPrimes_eq_zero_divisors]

/-- For a prime `p`, the only associated prime of `A / p` is `p`. -/
theorem pdec_ass_quotient (p : Ideal A) (hp : p.IsPrime) : pdecAss A (A ⧸ p) = {p} := by
  have key : ∀ x : A ⧸ p, x ≠ 0 → ∀ a : A, a • x = 0 ↔ a ∈ p := by
    intro x hx a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem] at hx
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact ⟨fun h => (hp.mem_or_mem h).resolve_right hx, fun h => p.mul_mem_right _ h⟩
  ext q
  constructor
  · rintro ⟨hq, x, hx⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hq.ne_top ((Ideal.eq_top_iff_one q).mpr ((hx 1).mpr (smul_zero _)))
    exact Ideal.ext fun a => (hx a).trans (key x hx0 a)
  · rintro rfl
    refine ⟨hp, 1, fun a => (key 1 ?_ a).symm⟩
    have := Ideal.Quotient.nontrivial_iff.mpr hp.ne_top
    exact one_ne_zero

/-- **Proposition (associated primes in exact sequences and localizations).** For an exact sequence
`0 → M' → M → M'' → 0` we have `Ass M' ⊆ Ass M ⊆ Ass M' ∪ Ass M''`. For a prime `p` we have
`Ass(A/p) = {p}`. If `A` is Noetherian and `S` a multiplicative set, then `Ass S⁻¹M` over `S⁻¹A`
consists of the ideals `S⁻¹p` for the `p ∈ Ass M` that do not meet `S`.

In Lean: the first part does not use that `M → M''` is surjective. -/
@[book "prop:pdec-ass-exact"]
theorem pdec_ass_exact :
    ((∀ {M' : Type v} {M'' : Type w} [AddCommGroup M'] [Module A M'] [AddCommGroup M'']
        [Module A M''] (f : M' →ₗ[A] M) (g : M →ₗ[A] M''), Function.Injective f →
          Function.Exact f g →
            pdecAss A M' ⊆ pdecAss A M ∧ pdecAss A M ⊆ pdecAss A M' ∪ pdecAss A M'') ∧
      ∀ p : Ideal A, p.IsPrime → pdecAss A (A ⧸ p) = {p}) ∧
      (IsNoetherianRing A → ∀ S : Submonoid A,
        pdecAss (Localization S) (LocalizedModule S M) =
          Ideal.map (algebraMap A (Localization S)) ''
            {p | p ∈ pdecAss A M ∧ Disjoint (S : Set A) p}) := by
  refine ⟨⟨?_, pdec_ass_quotient⟩, ?_⟩
  · intro M' M'' _ _ _ _ f g hf hfg
    constructor
    · rintro p ⟨hp, x, hx⟩
      refine ⟨hp, f x, fun a => ?_⟩
      rw [hx, ← map_smul, map_eq_zero_iff f hf]
    · rintro p ⟨hp, x, hx⟩
      by_cases h : ∃ a ∉ p, ∃ y, f y = a • x
      · obtain ⟨a, ha, y, hy⟩ := h
        refine Or.inl ⟨hp, y, fun b => ?_⟩
        rw [← map_eq_zero_iff f hf, map_smul, hy, ← mul_smul, ← hx]
        exact ⟨fun hb => p.mul_mem_right _ hb, fun hb => (hp.mem_or_mem hb).resolve_right ha⟩
      · refine Or.inr ⟨hp, g x, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
        · rw [← map_smul, (hx a).mp ha, map_zero]
        · by_contra hap
          rw [← map_smul] at ha
          exact h ⟨a, hap, (hfg _).mp ha⟩
  · intro _ S
    have : IsNoetherianRing (Localization S) := IsLocalization.isNoetherianRing S _ inferInstance
    have key :=
    Module.associatedPrimes.preimage_comap_associatedPrimes_eq_associatedPrimes_of_isLocalizedModule
        S (Localization S) (LocalizedModule.mkLinearMap S M)
    rw [pdec_ass_eq, pdec_ass_eq, ← key]
    ext q
    constructor
    · intro hq
      have hq' : q.IsPrime := by
        refine (IsLocalization.isPrime_iff_isPrime_disjoint S _ _).mpr ⟨hq.1, ?_⟩
        refine (IsLocalization.disjoint_under_iff S _ q).mpr fun h => hq.1.ne_top ?_
        rw [h, Ideal.comap_top]
      exact ⟨q.comap (algebraMap A (Localization S)),
        ⟨hq, ((IsLocalization.isPrime_iff_isPrime_disjoint S _ _).mp hq').2⟩,
        IsLocalization.map_under S _ q⟩
    · rintro ⟨p, ⟨hp, hpS⟩, rfl⟩
      have h : (p.map (algebraMap A (Localization S))).comap (algebraMap A (Localization S)) = p :=
        IsLocalization.under_map_of_isPrime_disjoint S (Localization S) hp.1 hpS
      rw [Set.mem_preimage, h]
      exact hp

/-- A chain of submodules `0 = M₀ ⊂ M₁ ⊂ ⋯ ⊂ Mₙ = M` such that the quotient of `Mᵢ₊₁` by `Mᵢ` is
isomorphic to `A / pᵢ` for the prime `pᵢ`. -/
structure PdecPrimeChain (n : ℕ) (N : Fin (n + 1) → Submodule A M) (p : Fin n → Ideal A) :
    Prop where
  /-- The ideals are prime. -/
  isPrime : ∀ i, (p i).IsPrime
  /-- The chain starts at `0`. -/
  bot : N 0 = ⊥
  /-- The chain ends at `M`. -/
  top : N (Fin.last n) = ⊤
  /-- The chain is strict. -/
  lt : ∀ i : Fin n, N i.castSucc < N i.succ
  /-- The quotients. -/
  quot : ∀ i : Fin n,
    Nonempty ((↥(N i.succ) ⧸ (N i.castSucc).submoduleOf (N i.succ)) ≃ₗ[A] A ⧸ p i)

private theorem pdec_ass_equiv {N : Type w} [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) :
    pdecAss A M ⊆ pdecAss A N := by
  rintro p ⟨hp, x, hx⟩
  refine ⟨hp, e x, fun a => ?_⟩
  rw [hx, ← map_smul, map_eq_zero_iff e e.injective]

/-- **Proposition (finitely many associated primes).** Let `A` be Noetherian and `M` a finitely
generated module. Then `M` has a chain of submodules `0 = M₀ ⊂ M₁ ⊂ ⋯ ⊂ Mₙ = M` with quotients
`A / pᵢ` for primes `pᵢ`. For every such chain the associated primes of `M` are among the `pᵢ`. In
particular `Ass M` is finite. -/
@[book "prop:pdec-ass-finite"]
theorem pdec_ass_finite [IsNoetherianRing A] [Module.Finite A M] :
    (∃ (n : ℕ) (N : Fin (n + 1) → Submodule A M) (p : Fin n → Ideal A), PdecPrimeChain n N p) ∧
      (∀ (n : ℕ) (N : Fin (n + 1) → Submodule A M) (p : Fin n → Ideal A),
        PdecPrimeChain n N p → pdecAss A M ⊆ Set.range p) ∧ (pdecAss A M).Finite := by
  refine ⟨?_, ?_, pdec_ass_eq A M ▸ associatedPrimes.finite A M⟩
  · obtain ⟨s, h0, h1⟩ := IsNoetherianRing.exists_relSeries_isQuotientEquivQuotientPrime A M
    have hs := s.step
    choose hle p e using fun i => (hs i : (s i.castSucc).IsQuotientEquivQuotientPrime (s i.succ))
    refine ⟨s.length, s, fun i => (p i).asIdeal, fun i => (p i).isPrime, h0, h1, fun i => ?_, e⟩
    refine lt_of_le_of_ne (hle i) fun h => ?_
    obtain ⟨e⟩ := e i
    have h1 : Nontrivial (A ⧸ (p i).asIdeal) :=
      Ideal.Quotient.nontrivial_iff.mpr (p i).isPrime.ne_top
    have h2 : (s i.castSucc).submoduleOf (s i.succ) = ⊤ := by
      rw [submoduleOf, ← h, comap_subtype_self]
    have h3 := e.toEquiv.nontrivial
    exact Submodule.Quotient.nontrivial_iff.mp h3 h2
  · intro n N p h
    have key : ∀ (i : ℕ) (hi : i < n + 1), pdecAss A (N ⟨i, hi⟩) ⊆ Set.range p := by
      intro i
      induction i with
      | zero =>
        rintro hi q ⟨hq, x, hx⟩
        have hx0 : x = 0 := by
          have this : (x : M) ∈ N 0 := x.2
          rw [h.bot, mem_bot] at this
          exact Subtype.ext this
        exact absurd ((Ideal.eq_top_iff_one q).mpr ((hx 1).mpr (by rw [hx0, smul_zero])))
          hq.ne_top
      | succ i ih =>
        intro hi
        let j : Fin n := ⟨i, by lia⟩
        obtain ⟨e⟩ := h.quot j
        have hle : N j.castSucc ≤ N j.succ := (h.lt j).le
        have h1 := ((pdec_ass_exact (A := A) (M := ↥(N j.succ))).1.1
          ((N j.castSucc).submoduleOf (N j.succ)).subtype
          ((N j.castSucc).submoduleOf (N j.succ)).mkQ (injective_subtype _)
          (LinearMap.exact_subtype_mkQ _)).2
        refine h1.trans (Set.union_subset ?_ ?_)
        · exact (pdec_ass_equiv (submoduleOfEquivOfLe hle)).trans (ih _)
        · refine (pdec_ass_equiv e).trans ?_
          rw [pdec_ass_quotient _ (h.isPrime j), Set.singleton_subset_iff]
          exact ⟨j, rfl⟩
    have h1 := key n (Nat.lt_succ_self n)
    rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl, h.top] at h1
    exact (pdec_ass_equiv topEquiv.symm).trans h1

/-- **Theorem (associated primes and the support).** Let `A` be Noetherian and `M` a finitely
generated module. Then `Ass M ⊆ Supp M`, and the minimal elements of `Ass M` and of `Supp M` are the
same. They are the minimal primes over `Ann(M)`. -/
@[book "thm:pdec-ass-supp"]
theorem pdec_ass_supp [IsNoetherianRing A] [Module.Finite A M] :
    (pdecAss A M ⊆ PrimeSpectrum.asIdeal '' Module.support A M) ∧
      {p | Minimal (· ∈ pdecAss A M) p} = (Module.annihilator A M).minimalPrimes ∧
        {p | Minimal (· ∈ PrimeSpectrum.asIdeal '' Module.support A M) p} =
          (Module.annihilator A M).minimalPrimes := by
  have hsupp : PrimeSpectrum.asIdeal '' Module.support A M =
      {p | p.IsPrime ∧ Module.annihilator A M ≤ p} := by
    rw [Module.support_eq_zeroLocus]
    ext p
    exact ⟨by rintro ⟨q, hq, rfl⟩; exact ⟨q.isPrime, hq⟩, fun h => ⟨⟨p, h.1⟩, h.2, rfl⟩⟩
  have hsub : pdecAss A M ⊆ {p | p.IsPrime ∧ Module.annihilator A M ≤ p} := by
    rintro p ⟨hp, x, hx⟩
    exact ⟨hp, fun a ha => (hx a).mpr (Module.mem_annihilator.mp ha x)⟩
  have hmin : (Module.annihilator A M).minimalPrimes ⊆ pdecAss A M :=
    pdec_ass_eq A M ▸ Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes A M
  refine ⟨hsupp ▸ hsub, ?_, by rw [hsupp]; rfl⟩
  ext p
  constructor
  · rintro ⟨hp, hp'⟩
    have := (hsub hp).1
    obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (hsub hp).2
    exact (le_antisymm hqp (hp' (hmin hq) hqp)) ▸ hq
  · exact fun hp => ⟨hmin hp, fun q hq hqp => hp.2 (hsub hq) hqp⟩

end Associated

/-- The associated primes of `M / N` for a submodule `N`, over a Noetherian ring. -/
private theorem pdec_ass_mod {M : Type v} [AddCommGroup M] [Module A M] [IsNoetherianRing A]
    (N : Submodule A M) : N.associatedPrimes = pdecAss A (M ⧸ N) := by
  ext p
  rw [Submodule.AssociatePrimes.mem_iff, Submodule.isAssociatedPrime_iff]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    refine ⟨N.mkQ x, fun a => ?_⟩
    rw [mem_colon_singleton, ← map_smul, mkQ_apply, Quotient.mk_eq_zero]
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := N.mkQ_surjective x
    refine ⟨x, Ideal.ext fun a => ?_⟩
    rw [hx, mem_colon_singleton, ← map_smul, mkQ_apply, Quotient.mk_eq_zero]

/-- **Proposition (the radicals are the associated primes).** Let `A` be Noetherian and
`I = q₁ ∩ ⋯ ∩ qᵣ` a minimal primary decomposition. The associated primes of `A / I` are the
radicals of the `qᵢ`. -/
@[book "prop:pdec-ass-decomposition"]
theorem pdec_ass_decomposition [IsNoetherianRing A] {I : Ideal A} {t : Finset (Ideal A)}
    (ht : PdecMinimalDecomposition I t) :
    pdecAss A (A ⧸ I) = Ideal.radical '' (t : Set (Ideal A)) := by
  rw [← pdec_ass_mod I, pdec_image_radical ht]
  ext p
  exact Submodule.isAssociatedPrime_def

/-! ### Isolated and embedded primes -/

/-- A prime `p` among the radicals of a minimal primary decomposition `t` is isolated if no other
of them lies inside it. -/
@[book "def:pdec-embedded-prime"]
def PdecIsolated (t : Finset (Ideal A)) (p : Ideal A) : Prop :=
  p ∈ Ideal.radical '' (t : Set (Ideal A)) ∧
    ∀ p' ∈ Ideal.radical '' (t : Set (Ideal A)), p' ≤ p → p' = p

/-- A prime `p` among the radicals of a minimal primary decomposition `t` is embedded if it is not
isolated, that is, if another of them lies inside it. -/
@[book "def:pdec-embedded-prime"]
def PdecEmbedded (t : Finset (Ideal A)) (p : Ideal A) : Prop :=
  p ∈ Ideal.radical '' (t : Set (Ideal A)) ∧
    ∃ p' ∈ Ideal.radical '' (t : Set (Ideal A)), p' < p

/-- An isolated primary component: a member of the decomposition whose radical is isolated. -/
@[book "def:pdec-isolated-component"]
def PdecIsolatedComponent (t : Finset (Ideal A)) (q : Ideal A) : Prop :=
  q ∈ t ∧ PdecIsolated t q.radical

/-- Every radical of the decomposition is either isolated or embedded, and not both. -/
theorem pdec_embedded_iff (t : Finset (Ideal A)) {p : Ideal A}
    (hp : p ∈ Ideal.radical '' (t : Set (Ideal A))) : PdecEmbedded t p ↔ ¬ PdecIsolated t p := by
  constructor
  · rintro ⟨-, p', hp', hlt⟩ ⟨-, h⟩
    exact hlt.ne (h p' hp' hlt.le)
  · intro h
    simp only [PdecIsolated, not_and, not_forall] at h
    obtain ⟨p', hp', hle, hne⟩ := h hp
    exact ⟨hp, p', hp', lt_of_le_of_ne hle hne⟩

private theorem pdec_isolated_eq {I : Ideal A} {t : Finset (Ideal A)}
    (ht : PdecMinimalDecomposition I t) : {p | PdecIsolated t p} = I.minimalPrimes := by
  obtain ⟨⟨hI, hprim⟩, -, -⟩ := (pdec_minimal_iff I t).mp ht
  have hle : ∀ p ∈ Ideal.radical '' (t : Set (Ideal A)), p.IsPrime ∧ I ≤ p := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨Ideal.isPrime_radical (hprim q hq), hI ▸ (iInf₂_le q hq).trans Ideal.le_radical⟩
  have hmin := Ideal.IsMinimalPrimaryDecomposition.minimalPrimes_subset_image_radical ht
  ext p
  constructor
  · rintro ⟨hp, h⟩
    have := (hle p hp).1
    obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le (hle p hp).2
    exact h q (hmin hq) hqp ▸ hq
  · exact fun hp => ⟨hmin hp, fun p' hp' h => le_antisymm h (hp.2 (hle p' hp') h)⟩

/-- **Proposition (isolated primes are minimal primes).** If `I` has a minimal primary
decomposition, then its isolated primes are exactly the primes minimal over `I`. Then `rad(I)` is
the intersection of the isolated primes, and the components of `V(I)` are the sets `V(p)` for the
isolated `p`. -/
@[book "prop:pdec-isolated-minimal"]
theorem pdec_isolated_minimal {I : Ideal A} {t : Finset (Ideal A)}
    (ht : PdecMinimalDecomposition I t) :
    {p | PdecIsolated t p} = I.minimalPrimes ∧ I.radical = sInf {p | PdecIsolated t p} ∧
      {Z | Maximal (fun s : Set (PrimeSpectrum A) =>
        IsIrreducible s ∧ s ⊆ zeroLocus (I : Set A)) Z} =
        (fun p : Ideal A => zeroLocus (p : Set A)) '' {p | PdecIsolated t p} := by
  have h := pdec_isolated_eq ht
  exact ⟨h, by rw [h, Ideal.sInf_minimalPrimes], by rw [h]; exact (prsp_minimal_components I).2.2⟩

private theorem pdec_isolated_formula {I : Ideal A} {t : Finset (Ideal A)}
    (ht : PdecMinimalDecomposition I t) {q : Ideal A} (hq : PdecIsolatedComponent t q) (a : A) :
    a ∈ q ↔ ∃ s ∉ q.radical, s * a ∈ I := by
  classical
  obtain ⟨⟨hI, hprim⟩, hinj, -⟩ := (pdec_minimal_iff I t).mp ht
  obtain ⟨hqt, -, hiso⟩ := hq
  have hqp := Ideal.isPrime_radical (hprim q hqt)
  constructor
  · intro ha
    have h1 : ¬ (t.erase q).inf id ≤ q.radical := by
      intro h
      obtain ⟨r, hr, hrq⟩ := (Ideal.IsPrime.inf_le' hqp).mp h
      rw [Finset.mem_erase] at hr
      have h2 := hiso r.radical ⟨r, hr.2, rfl⟩ (hqp.radical_le_iff.mpr hrq)
      exact hr.1 (hinj hr.2 hqt h2)
    obtain ⟨s, hs, hs'⟩ := Set.not_subset.mp h1
    refine ⟨s, hs', ?_⟩
    rw [hI]
    simp only [mem_iInf]
    intro r hr
    by_cases hrq : r = q
    · exact hrq ▸ Ideal.mul_mem_left _ _ ha
    · exact Ideal.mul_mem_right _ _
        ((Finset.inf_le (Finset.mem_erase.mpr ⟨hrq, hr⟩) : (t.erase q).inf id ≤ r) hs)
  · rintro ⟨s, hs, h⟩
    have h1 : I ≤ q := hI ▸ iInf₂_le q hqt
    rw [mul_comm] at h
    exact ((Ideal.isPrimary_iff.mp (hprim q hqt)).2 (h1 h)).resolve_right hs

/-- **The second uniqueness theorem.** Let `I = q₁ ∩ ⋯ ∩ qᵣ` be a minimal primary decomposition,
let `q` be an isolated component and `p` its radical. Then `q` is the inverse image of `I A_p` under
`A → A_p`, and it is the set of the `a` with `s a ∈ I` for some `s ∉ p`. So the isolated components
depend only on `I`. -/
@[book "thm:pdec-second-uniqueness"]
theorem pdec_second_uniqueness {I : Ideal A} {t : Finset (Ideal A)}
    (ht : PdecMinimalDecomposition I t) {q : Ideal A} (hq : PdecIsolatedComponent t q) :
    ((∀ [q.radical.IsPrime], q = (I.map (algebraMap A (Localization.AtPrime q.radical))).comap
        (algebraMap A (Localization.AtPrime q.radical))) ∧
      ∀ a, a ∈ q ↔ ∃ s ∉ q.radical, s * a ∈ I) ∧
      ∀ t' : Finset (Ideal A), PdecMinimalDecomposition I t' → PdecIsolatedComponent t' q := by
  have hform := pdec_isolated_formula ht hq
  refine ⟨⟨fun {_} => Ideal.ext fun a => ?_, hform⟩, fun t' ht' => ?_⟩
  · rw [hform, Ideal.mem_comap,
      IsLocalization.algebraMap_mem_map_algebraMap_iff q.radical.primeCompl]
    rfl
  · have h1 : PdecIsolated t' q.radical := by
      have := (pdec_isolated_eq ht).trans (pdec_isolated_eq ht').symm
      exact (Set.ext_iff.mp this _).mp hq.2
    obtain ⟨q', hq't, hq'⟩ := h1.1
    have h2 : PdecIsolatedComponent t' q' := ⟨hq't, hq'.symm ▸ h1⟩
    have h3 : q' = q := by
      ext a
      rw [hform, pdec_isolated_formula ht' h2, hq']
    exact h3 ▸ h2

/-! ### Primary submodules -/

section Modules

variable {M : Type v} [AddCommGroup M] [Module A M]

/-- A primary submodule: a submodule `N ≠ M` such that every zero divisor on `M / N` is nilpotent on
`M / N`.

In Lean: Mathlib's `Submodule.IsPrimary`. The form of the book is `pdec_primary_submodule_iff`. -/
@[book "def:pdec-primary-submodule"]
abbrev PdecPrimarySubmodule (N : Submodule A M) : Prop := N.IsPrimary

open Pointwise in
/-- The submodule `N` is primary when `N ≠ M`, and `a x ∈ N` with `x ∉ N` implies `aⁿ M ⊆ N` for
some `n ≥ 1`. -/
theorem pdec_primary_submodule_iff (N : Submodule A M) :
    PdecPrimarySubmodule N ↔ N ≠ ⊤ ∧
      ∀ (a : A) (x : M), a • x ∈ N → x ∉ N → ∃ n, 1 ≤ n ∧ ∀ y : M, a ^ n • y ∈ N := by
  have h : ∀ (a : A) (n : ℕ), (a ^ n • (⊤ : Submodule A M) ≤ N) ↔ ∀ y : M, a ^ n • y ∈ N :=
    fun a n => ⟨fun h y => h (smul_mem_pointwise_smul y _ ⊤ trivial), by
      rintro h _ ⟨y, -, rfl⟩
      exact h y⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a x hax hx => ?_⟩
    obtain ⟨n, hn⟩ := (h2 hax).resolve_left hx
    refine ⟨n + 1, by lia, fun y => ?_⟩
    rw [pow_succ', mul_smul]
    exact N.smul_mem a ((h a n).mp hn y)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun {a x} hax => ?_⟩
    by_cases hx : x ∈ N
    · exact Or.inl hx
    · obtain ⟨n, -, hn⟩ := h2 a x hax hx
      exact Or.inr ⟨n, (h a n).mpr hn⟩

/-- An irreducible submodule: a submodule `N ≠ M` such that `N = N₁ ∩ N₂` implies `N = N₁` or
`N = N₂`. For `M = A` it is an irreducible ideal. -/
@[book "def:pdec-irreducible"]
def PdecIrreducible (N : Submodule A M) : Prop :=
  N ≠ ⊤ ∧ ∀ N₁ N₂ : Submodule A M, N = N₁ ⊓ N₂ → N = N₁ ∨ N = N₂

/-- The irreducible submodules are the elements of the lattice of submodules that Mathlib calls
`InfIrred`. -/
theorem pdec_irreducible_iff (N : Submodule A M) : PdecIrreducible N ↔ InfIrred N := by
  rw [PdecIrreducible, InfIrred, isMax_iff_eq_top]
  refine and_congr Iff.rfl ⟨fun h N₁ N₂ h' => ?_, fun h N₁ N₂ h' => ?_⟩
  · exact (h N₁ N₂ h'.symm).imp Eq.symm Eq.symm
  · exact (h h'.symm).imp Eq.symm Eq.symm

/-- **Proposition (irreducible submodules are primary).** Let `M` be a Noetherian module. Every
submodule is an intersection of finitely many irreducible submodules, and every irreducible
submodule is primary.

In Lean: for `N = M` the intersection is the empty one. -/
@[book "prop:pdec-irreducible-primary"]
theorem pdec_irreducible_primary [IsNoetherian A M] :
    (∀ N : Submodule A M, ∃ s : Finset (Submodule A M),
      (N = ⨅ L ∈ s, L) ∧ ∀ L ∈ s, PdecIrreducible L) ∧
      ∀ N : Submodule A M, PdecIrreducible N → PdecPrimarySubmodule N := by
  refine ⟨fun N => ?_, fun N hN => ((pdec_irreducible_iff N).mp hN).isPrimary⟩
  obtain ⟨s, hs, h⟩ := exists_infIrred_decomposition N
  exact ⟨s, by rw [← hs, Finset.inf_eq_iInf]; rfl, fun L hL => (pdec_irreducible_iff L).mpr (h hL)⟩

open Classical in
/-- **Corollary (primary decomposition of modules).** Let `A` be Noetherian, `M` a finitely
generated module, and `N` a submodule. There is a decomposition `N = N₁ ∩ ⋯ ∩ Nᵣ` with `Nᵢ` a
`pᵢ`-primary submodule, the `pᵢ` distinct, and no `Nᵢ` containing the intersection of the others.
For every such decomposition the set of the `pᵢ` is `Ass(M/N)`.

In Lean: the decomposition is Mathlib's `Submodule.IsMinimalPrimaryDecomposition`, and the prime of
a primary submodule `L` is the radical of `(L : M)`. -/
@[book "cor:pdec-modules"]
theorem pdec_modules [IsNoetherianRing A] [Module.Finite A M] (N : Submodule A M) :
    (∃ t : Finset (Submodule A M), N.IsMinimalPrimaryDecomposition t) ∧
      ∀ t : Finset (Submodule A M), N.IsMinimalPrimaryDecomposition t →
        (fun L : Submodule A M => (L.colon Set.univ).radical) '' t = pdecAss A (M ⧸ N) := by
  refine ⟨?_, fun t ht => ?_⟩
  · obtain ⟨t, ht⟩ := (Submodule.isLasker A M).exists_isMinimalPrimaryDecomposition N
    exact ⟨t, by convert ht⟩
  · rw [ht.image_radical_eq_associated_primes, pdec_ass_mod]

end Modules

/-! ### Monomial ideals -/

section Monomial

open MvPolynomial

variable {σ : Type v} {k : Type u} [Field k]

/-- A monomial ideal of a polynomial ring: an ideal that is generated by monomials. -/
def PdecMonomialIdeal (I : Ideal (MvPolynomial σ k)) : Prop :=
  ∃ S : Set (σ →₀ ℕ), I = Ideal.span ((fun s => monomial s (1 : k)) '' S)

/-- **Proposition (splitting a monomial).** Let `I` be a monomial ideal of a polynomial ring over a
field, and `u` and `v` monomials with no variable in common. Then
`(I, u v) = (I, u) ∩ (I, v)`.

In Lean: `u` and `v` are the exponents of the monomials. -/
@[book "prop:pdec-monomial"]
theorem pdec_monomial {I : Ideal (MvPolynomial σ k)} (hI : PdecMonomialIdeal I) (u v : σ →₀ ℕ)
    (huv : ∀ i, u i = 0 ∨ v i = 0) :
    I ⊔ Ideal.span {monomial u 1 * monomial v 1} =
      (I ⊔ Ideal.span {monomial u 1}) ⊓ (I ⊔ Ideal.span {monomial v 1}) := by
  obtain ⟨S, rfl⟩ := hI
  have h : ∀ (w : σ →₀ ℕ) (f : MvPolynomial σ k),
      f ∈ Ideal.span ((fun s => monomial s (1 : k)) '' S) ⊔ Ideal.span {monomial w 1} ↔
        ∀ m ∈ f.support, (∃ s ∈ S, s ≤ m) ∨ w ≤ m := by
    intro w f
    rw [← Set.image_singleton (f := fun s => monomial s (1 : k)), ← Ideal.span_union,
      ← Set.image_union, mem_ideal_span_monomial_image]
    refine forall₂_congr fun m _ => ?_
    simp [or_and_right, exists_or, or_comm]
  ext f
  rw [monomial_mul_monomial, one_mul, Submodule.mem_inf, h, h, h, ← forall₂_and]
  refine forall₂_congr fun m _ => ?_
  rw [← or_and_left]
  refine or_congr Iff.rfl ⟨fun hm => ?_, fun hm i => ?_⟩
  · exact ⟨le_self_add.trans hm, le_add_self.trans hm⟩
  · have h1 := hm.1 i
    have h2 := hm.2 i
    rw [Finsupp.add_apply]
    rcases huv i with h | h <;> lia

/-- The ideal that is generated by the powers `xᵢ ^ aᵢ` of the variables with `i` in `s`. -/
noncomputable def pdecPowers (k : Type u) [Field k] (s : Set σ) (a : σ → ℕ) :
    Ideal (MvPolynomial σ k) :=
  Ideal.span ((fun i => (X i : MvPolynomial σ k) ^ a i) '' s)

private theorem pdec_mem_powers (s : Set σ) (a : σ → ℕ) (f : MvPolynomial σ k) :
    f ∈ pdecPowers k s a ↔ ∀ m ∈ f.support, ∃ i ∈ s, a i ≤ m i := by
  classical
  have h : (fun i => (X i : MvPolynomial σ k) ^ a i) '' s =
      (fun m => monomial m (1 : k)) '' ((fun i => Finsupp.single i (a i)) '' s) := by
    rw [Set.image_image]
    exact Set.image_congr fun i _ => by rw [X_pow_eq_monomial]
  rw [pdecPowers, h, mem_ideal_span_monomial_image]
  refine forall₂_congr fun m _ => ?_
  simp

/-- Modulo an ideal of the form above a polynomial is equal to one whose monomials all lie outside
the ideal. -/
private theorem pdec_reduce (s : Set σ) (a : σ → ℕ) (f : MvPolynomial σ k) :
    ∃ g, f - g ∈ pdecPowers k s a ∧ ∀ m ∈ g.support, ∀ i ∈ s, m i < a i := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial m c =>
    by_cases h : ∃ i ∈ s, a i ≤ m i
    · refine ⟨0, ?_, by simp⟩
      rw [sub_zero, pdec_mem_powers]
      intro m' hm'
      rwa [Finset.mem_singleton.mp (support_monomial_subset hm')]
    · refine ⟨monomial m c, by simp, fun m' hm' i hi => ?_⟩
      rw [Finset.mem_singleton.mp (support_monomial_subset hm')]
      push Not at h
      exact h i hi
  | add f f' hf hf' =>
    obtain ⟨g, hg, h⟩ := hf
    obtain ⟨g', hg', h'⟩ := hf'
    refine ⟨g + g', ?_, fun m hm => ?_⟩
    · rw [add_sub_add_comm]
      exact Ideal.add_mem _ hg hg'
    · exact (Finset.mem_union.mp (support_add hm)).elim (h m) (h' m)

/-- **Lemma (ideals generated by powers of variables).** In a polynomial ring over a field let `q`
be generated by the powers `xᵢ ^ aᵢ`, `aᵢ ≥ 1`, of some of the variables. The ideal `q` is primary,
and its radical is generated by the same variables. If `J₁, ..., Jₜ` are monomial ideals and no
`Jₗ` lies in `q`, then their intersection does not lie in `q`.

In Lean: `s` is the set of the indices of the chosen variables. -/
@[book "lem:pdec-monomial-pieces"]
theorem pdec_monomial_pieces (s : Set σ) (a : σ → ℕ) (ha : ∀ i ∈ s, 1 ≤ a i) :
    PdecPrimaryTo (Ideal.span ((X : σ → MvPolynomial σ k) '' s)) (pdecPowers k s a) ∧
      ∀ (t : ℕ) (J : Fin t → Ideal (MvPolynomial σ k)), (∀ l, PdecMonomialIdeal (J l)) →
        (∀ l, ¬ J l ≤ pdecPowers k s a) → ¬ (⨅ l, J l) ≤ pdecPowers k s a := by
  classical
  have hP : Ideal.span ((X : σ → MvPolynomial σ k) '' s) = pdecPowers k s fun _ => 1 := by
    simp [pdecPowers]
  have hp : (Ideal.span ((X : σ → MvPolynomial σ k) '' s)).IsPrime := span_X_image_isPrime s
  have hrad : (pdecPowers k s a).radical = Ideal.span ((X : σ → MvPolynomial σ k) '' s) := by
    refine le_antisymm (hp.radical_le_iff.mpr ?_) ?_
    · rw [pdecPowers, Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      have hi' : (X i : MvPolynomial σ k) ∈ Ideal.span ((X : σ → MvPolynomial σ k) '' s) :=
        Ideal.subset_span ⟨i, hi, rfl⟩
      exact Ideal.pow_mem_of_mem _ hi' _ (ha i hi)
    · rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨a i, Ideal.subset_span ⟨i, hi, rfl⟩⟩
  refine ⟨⟨Ideal.isPrimary_iff.mpr ⟨fun h => ?_, fun {f g} hfg => ?_⟩, hrad⟩, ?_⟩
  · rw [h, Ideal.radical_top] at hrad
    exact hp.ne_top hrad.symm
  · rw [hrad]
    by_contra hcon
    push Not at hcon
    obtain ⟨hf, hg⟩ := hcon
    obtain ⟨f', hff', hf'⟩ := pdec_reduce s a f
    obtain ⟨g', hgg', hg'⟩ := pdec_reduce s (fun _ => 1) g
    have hf0 : f' ≠ 0 := by
      rintro rfl
      exact hf (by simpa using hff')
    have hg0 : g' ≠ 0 := by
      rintro rfl
      exact hg (hP ▸ by simpa using hgg')
    have h1 : f' * g ∈ pdecPowers k s a := by
      have := Ideal.sub_mem _ hfg (Ideal.mul_mem_right g _ hff')
      rwa [show f * g - (f - f') * g = f' * g by ring] at this
    obtain ⟨N, hN⟩ : g - g' ∈ (pdecPowers k s a).radical := by rwa [hrad, hP]
    have h2 : f' * g' ^ N ∈ pdecPowers k s a := by
      obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow g' (g' - g) N
      rw [sub_sub_cancel] at hc
      have h3 : (g' - g) ^ N ∈ pdecPowers k s a := by
        rw [← neg_sub g g', neg_pow]
        exact Ideal.mul_mem_left _ _ hN
      rw [show f' * g' ^ N = f' * g * c + f' * (g' - g) ^ N by linear_combination f' * hc]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ h1) (Ideal.mul_mem_left _ _ h3)
    have h4 : ∀ n, ∀ m ∈ (g' ^ n).support, ∀ i ∈ s, m i = 0 := by
      intro n
      induction n with
      | zero =>
        intro m hm i _
        have := (mem_support_iff.mp hm)
        rw [pow_zero, coeff_one, ne_eq, ite_eq_right_iff, not_forall] at this
        obtain ⟨h, -⟩ := this
        rw [← h, Finsupp.zero_apply]
      | succ n ih =>
        intro m hm i hi
        rw [pow_succ] at hm
        obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
        rw [Finsupp.add_apply, ih m₁ hm₁ i hi, Nat.lt_one_iff.mp (hg' m₂ hm₂ i hi)]
    have h5 : f' * g' ^ N ≠ 0 := mul_ne_zero hf0 (pow_ne_zero N hg0)
    obtain ⟨m, hm⟩ := support_nonempty.mpr h5
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
    obtain ⟨i, hi, h6⟩ := (pdec_mem_powers s a _).mp h2 _ hm
    rw [Finsupp.add_apply, h4 N m₂ hm₂ i hi, add_zero] at h6
    exact absurd h6 (not_le.mpr (hf' m₁ hm₁ i hi))
  · intro t J hJ hJq hle
    have h1 : ∀ l, ∃ m : σ →₀ ℕ, monomial m (1 : k) ∈ J l ∧ ∀ i ∈ s, m i < a i := by
      intro l
      obtain ⟨S, hS⟩ := hJ l
      by_contra hcon
      push Not at hcon
      refine hJq l ?_
      rw [hS, Ideal.span_le]
      rintro _ ⟨m, hm, rfl⟩
      rw [SetLike.mem_coe, pdec_mem_powers]
      intro m' hm'
      rw [Finset.mem_singleton.mp (support_monomial_subset hm')]
      exact hcon m (hS ▸ Ideal.subset_span ⟨m, hm, rfl⟩)
    choose m hm hm' using h1
    let u : σ →₀ ℕ := Finset.univ.sup m
    have hu : monomial u (1 : k) ∈ ⨅ l, J l := by
      rw [mem_iInf]
      intro l
      have hle : m l ≤ u := Finset.le_sup (f := m) (Finset.mem_univ l)
      rw [show monomial u (1 : k) = monomial (u - m l) 1 * monomial (m l) 1 by
        rw [monomial_mul_monomial, one_mul, tsub_add_cancel_of_le hle]]
      exact Ideal.mul_mem_left _ _ (hm l)
    obtain ⟨i, hi, h⟩ := (pdec_mem_powers s a _).mp (hle hu) u (by simp [mem_support_iff])
    have h2 : u i < a i := by
      have h3 : ∀ T : Finset (Fin t), (T.sup m) i < a i := by
        intro T
        induction T using Finset.induction_on with
        | empty => exact ha i hi
        | insert l T _ ih =>
          rw [Finset.sup_insert, Finsupp.sup_apply]
          exact max_lt (hm' l i hi) ih
      exact h3 _
    exact absurd h (not_le.mpr h2)

end Monomial

end Math3.A7
