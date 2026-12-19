/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.ComputeDegree
import Math3.A4.Ch01RingsIdeals

/-!
# A4 Chapter 6: Irreducibility Tests

The statements of Chapter 6 of A4 Rings: the root test in degree 2 and 3, reduction modulo a
prime, the Eisenstein criterion, the shift `x ↦ x + a`, the cyclotomic polynomial `Φ_p`, and the
polynomial `x⁴ + 1`.

The count of irreducible polynomials over `𝔽_p` (the product formula for `x^{p^n} - x`, the sum
`∑ d N_p(d) = p^n` and its bounds), the degree pattern of a factorization modulo `p`, the bound
on the coefficients of a factor, the degrees of the factors of `Φ_n` modulo `q`, and the roots
of `x⁴ + 1` modulo `p` are not stated here.
-/

namespace Math3.A4

open Polynomial

/-- Over a field, a polynomial of degree 2 or 3 is irreducible exactly when it has no root. -/
@[book "thm:irrt-degree-three"]
theorem irreducible_iff_no_root {F : Type*} [Field F] (f : F[X])
    (hdeg : f.natDegree = 2 ∨ f.natDegree = 3) :
    Irreducible f ↔ ∀ a : F, ¬f.IsRoot a := by
  have h2 : 2 ≤ f.natDegree := by omega
  have h3 : f.natDegree ≤ 3 := by omega
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at h2
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three h2 h3, Multiset.eq_zero_iff_forall_notMem]
  simp only [mem_roots hf0]

/-- The reduction modulo `p` of `f ∈ ℤ[x]`: each coefficient is sent to its class in `𝔽_p`. -/
@[book "def:irrt-reduction"]
noncomputable abbrev reduceMod (p : ℕ) (f : ℤ[X]) : (ZMod p)[X] :=
  f.map (Int.castRingHom (ZMod p))

/-- The coefficients of the reduction are the classes of the coefficients. -/
theorem coeff_reduceMod (p : ℕ) (f : ℤ[X]) (i : ℕ) :
    (reduceMod p f).coeff i = (f.coeff i : ZMod p) := by
  simp [reduceMod]

/-- The reduction test: let `f ∈ ℤ[x]` be primitive of degree at least 1, and let the prime `p`
not divide the leading coefficient. If the reduction of `f` is irreducible in `𝔽_p[x]`, then
`f` is irreducible in `ℤ[x]` and in `ℚ[x]`. -/
@[book "thm:irrt-mod-p"]
theorem irreducible_of_reduceMod (p : ℕ) [Fact p.Prime] (f : ℤ[X]) (hprim : f.IsPrimitive)
    (hdeg : 1 ≤ f.natDegree) (hlead : ¬(p : ℤ) ∣ f.leadingCoeff)
    (hirr : Irreducible (reduceMod p f)) :
    Irreducible f ∧ Irreducible (f.map (algebraMap ℤ ℚ)) := by
  set φ := Int.castRingHom (ZMod p)
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hdeg
  have hmap : (f.map φ).natDegree = f.natDegree := by
    refine natDegree_map_of_leadingCoeff_ne_zero φ ?_
    rwa [eq_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hmap0 : f.map φ ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hmap
    omega
  have key : ∀ a b : ℤ[X], f = a * b → IsUnit (a.map φ) → IsUnit a := by
    intro a b hab hu
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hab
      exact hf0 hab
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hab
      exact hf0 hab
    have h1 := natDegree_mul ha0 hb0
    have hm : f.map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
    have hma0 : a.map φ ≠ 0 := by
      intro h
      rw [h, zero_mul] at hm
      exact hmap0 hm
    have hmb0 : b.map φ ≠ 0 := by
      intro h
      rw [h, mul_zero] at hm
      exact hmap0 hm
    have h2 := natDegree_mul hma0 hmb0
    rw [← hm] at h2
    have h3 : (a.map φ).natDegree ≤ a.natDegree := natDegree_map_le
    have h4 : (b.map φ).natDegree ≤ b.natDegree := natDegree_map_le
    have h5 := natDegree_eq_zero_of_isUnit hu
    rw [← hab] at h1
    have ha : a.natDegree = 0 := by omega
    have hC := eq_C_of_natDegree_eq_zero ha
    rw [hC]
    refine isUnit_C.mpr (hprim _ ?_)
    rw [← hC]
    exact Dvd.intro b hab.symm
  have hZ : Irreducible f := by
    refine irreducible_iff.mpr ⟨fun hu => ?_, fun a b hab => ?_⟩
    · have := natDegree_eq_zero_of_isUnit hu
      omega
    · have hm : reduceMod p f = a.map φ * b.map φ := by
        rw [reduceMod, hab, Polynomial.map_mul]
      rcases hirr.isUnit_or_isUnit hm with h | h
      · exact Or.inl (key a b hab h)
      · exact Or.inr (key b a (by rw [hab, mul_comm]) h)
  exact ⟨hZ, (hprim.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hZ⟩

/-- `f = a_n x^n + ⋯ + a_0` of degree `n ≥ 1` is Eisenstein at the prime `p` when `p` divides
`a_0, …, a_{n-1}`, `p` does not divide `a_n`, and `p²` does not divide `a_0`. -/
@[book "def:irrt-eisenstein"]
def IsEisenstein (f : ℤ[X]) (p : ℕ) : Prop :=
  1 ≤ f.natDegree ∧ (∀ i < f.natDegree, (p : ℤ) ∣ f.coeff i) ∧ ¬(p : ℤ) ∣ f.leadingCoeff ∧
    ¬(p : ℤ) ^ 2 ∣ f.coeff 0

/-- An Eisenstein polynomial of the book is `IsEisensteinAt` the ideal `(p)` of Mathlib. -/
theorem isEisenstein_iff (f : ℤ[X]) (p : ℕ) :
    IsEisenstein f p ↔ 1 ≤ f.natDegree ∧ f.IsEisensteinAt (Ideal.span {(p : ℤ)}) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, ⟨by rwa [Ideal.mem_span_singleton], fun hn => Ideal.mem_span_singleton.mpr
      (h2 _ hn), by rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton]⟩⟩
  · rintro ⟨h1, hE⟩
    refine ⟨h1, fun i hi => Ideal.mem_span_singleton.mp (hE.mem hi), ?_, ?_⟩
    · rw [← Ideal.mem_span_singleton]
      exact hE.leading
    · rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
      exact hE.notMem

/-- A primitive Eisenstein polynomial is irreducible in `ℤ[x]`. -/
theorem IsEisenstein.irreducible {f : ℤ[X]} {p : ℕ} (hp : p.Prime) (hf : IsEisenstein f p)
    (hprim : f.IsPrimitive) : Irreducible f := by
  obtain ⟨h1, hE⟩ := (isEisenstein_iff f p).mp hf
  have hprime : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  exact hE.irreducible hprime hprim h1

/-- The Eisenstein criterion: an Eisenstein polynomial at a prime `p` is irreducible in `ℚ[x]`,
and it is irreducible in `ℤ[x]` when it is primitive. -/
@[book "thm:irrt-eisenstein"]
theorem eisenstein {f : ℤ[X]} {p : ℕ} (hp : p.Prime) (hf : IsEisenstein f p) :
    Irreducible (f.map (algebraMap ℤ ℚ)) ∧ (f.IsPrimitive → Irreducible f) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨h1, h2, h3, h4⟩ := hf
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at h1
  set c := f.content
  set g := f.primPart
  have hfg : f = C c * g := eq_C_content_mul_primPart f
  have hc0 : c ≠ 0 := by
    intro h
    exact hf0 (content_eq_zero_iff.mp h)
  have hcoeff : ∀ i, f.coeff i = c * g.coeff i := fun i => by rw [hfg, coeff_C_mul]
  have hdeg : g.natDegree = f.natDegree := by rw [hfg, natDegree_C_mul hc0]
  have hpc : ¬(p : ℤ) ∣ c := fun h => h3 (h.trans (content_dvd_coeff _))
  have hg : IsEisenstein g p := by
    refine ⟨hdeg ▸ h1, fun i hi => ?_, fun h => h3 ?_, fun h => h4 ?_⟩
    · have := h2 i (hdeg ▸ hi)
      rw [hcoeff] at this
      exact (hpZ.dvd_or_dvd this).resolve_left hpc
    · rw [leadingCoeff, ← hdeg, hcoeff]
      exact h.mul_left c
    · rw [hcoeff]
      exact h.mul_left c
  have hgirr : Irreducible g := hg.irreducible hp (isPrimitive_primPart f)
  refine ⟨?_, fun hprim => IsEisenstein.irreducible hp ?_ hprim⟩
  · have hgQ := ((isPrimitive_primPart f).irreducible_iff_irreducible_map_fraction_map
      (K := ℚ)).mp hgirr
    rw [hfg, Polynomial.map_mul, map_C]
    refine (irreducible_isUnit_mul (isUnit_C.mpr (IsUnit.mk0 _ ?_))).mpr hgQ
    exact (map_ne_zero_iff _ (algebraMap ℤ ℚ).injective_int).mpr hc0
  · exact ⟨h1, h2, h3, h4⟩

/-- For `n ≥ 1` and a prime `p`, `x^n - p` is irreducible over `ℚ`. -/
@[book "cor:irrt-x-n-minus-p"]
theorem X_pow_sub_prime_irreducible {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    Irreducible (X ^ n - C (p : ℚ)) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdeg : (X ^ n - C (p : ℤ)).natDegree = n := natDegree_X_pow_sub_C _
  have hmon : (X ^ n - C (p : ℤ)).Monic := monic_X_pow_sub_C _ (by omega)
  have hE : IsEisenstein (X ^ n - C (p : ℤ)) p := by
    refine ⟨by omega, fun i hi => ?_, ?_, ?_⟩
    · rw [hdeg] at hi
      rw [coeff_sub, coeff_X_pow, coeff_C]
      split_ifs <;> first | omega | simp
    · rw [hmon.leadingCoeff]
      exact hpZ.not_dvd_one
    · have hc0 : (X ^ n - C (p : ℤ)).coeff 0 = -(p : ℤ) := by
        simp [coeff_X_pow, show (0 : ℕ) ≠ n by omega]
      rw [hc0, dvd_neg, sq]
      intro h
      have : (p : ℤ) ∣ 1 := (mul_dvd_mul_iff_left hp0).mp (by rwa [mul_one])
      exact hpZ.not_dvd_one this
  have := (eisenstein hp hE).1
  rwa [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_natCast] at this

/-- The shift: `f(x)` is irreducible exactly when `f(x + a)` is irreducible. -/
@[book "prop:irrt-shift"]
theorem irreducible_shift {R : Type*} [CommRing R] [IsDomain R] (f : R[X]) (a : R) :
    Irreducible f ↔ Irreducible (f.comp (X + C a)) := by
  have e : algEquivAevalXAddC a f = f.comp (X + C a) := by
    rw [algEquivAevalXAddC_apply, comp_eq_aeval]
  rw [← e]
  exact (MulEquiv.irreducible_iff (algEquivAevalXAddC a)).symm

/-- For a prime `p`, `Φ_p = x^{p-1} + ⋯ + x + 1` is irreducible over `ℚ`. -/
@[book "prop:irrt-cyclotomic-prime"]
theorem cyclotomic_prime_irreducible (p : ℕ) [hp : Fact p.Prime] :
    Irreducible (∑ i ∈ Finset.range p, X ^ i : ℚ[X]) := by
  rw [← cyclotomic_prime ℚ p]
  exact cyclotomic.irreducible_rat hp.out.pos

/-- If `g²` divides `f`, then `g` divides the derivative `Df`. -/
@[book "lem:irrt-squarefree"]
theorem dvd_derivative_of_sq_dvd {F : Type*} [Field F] {f g : F[X]} (h : g ^ 2 ∣ f) :
    g ∣ derivative f := by
  obtain ⟨k, rfl⟩ := h
  rw [sq, derivative_mul, derivative_mul]
  exact ⟨derivative g * k + derivative g * k + g * derivative k, by ring⟩

/-- In `𝔽_p`, the product of two nonzero non squares is a square. -/
@[book "lem:irrt-squares"]
theorem mul_isSquare_of_not_isSquare {p : ℕ} [Fact p.Prime] {a b : ZMod p} (ha : a ≠ 0)
    (hb : b ≠ 0) (ha' : ¬IsSquare a) (hb' : ¬IsSquare b) : IsSquare (a * b) := by
  rw [ZMod.euler_criterion p ha] at ha'
  rw [ZMod.euler_criterion p hb] at hb'
  rw [ZMod.euler_criterion p (mul_ne_zero ha hb), mul_pow,
    (ZMod.pow_div_two_eq_neg_one_or_one p ha).resolve_left ha',
    (ZMod.pow_div_two_eq_neg_one_or_one p hb).resolve_left hb']
  norm_num

/-- `x⁴ + 1` is irreducible over `ℚ`, and its reduction modulo every prime `p` is reducible. -/
@[book "prop:irrt-x4-plus-1"]
theorem X_pow_four_add_one :
    Irreducible (X ^ 4 + 1 : ℚ[X]) ∧
      ∀ (p : ℕ) [Fact p.Prime], ¬Irreducible (X ^ 4 + 1 : (ZMod p)[X]) := by
  refine ⟨?_, fun p _ => ?_⟩
  · have h8 : cyclotomic 8 ℚ = X ^ 4 + 1 := by
      rw [show (8 : ℕ) = 2 ^ (2 + 1) by norm_num, cyclotomic_prime_pow_eq_geom_sum Nat.prime_two,
        Finset.sum_range_succ, Finset.sum_range_one]
      ring
    rw [← h8]
    exact cyclotomic.irreducible_rat (by norm_num)
  have key : ∀ g h : (ZMod p)[X], g.Monic → h.Monic → g.natDegree = 2 → h.natDegree = 2 →
      X ^ 4 + 1 = g * h → ¬Irreducible (X ^ 4 + 1 : (ZMod p)[X]) := by
    intro g h hg hh dg dh e hirr
    rcases hirr.isUnit_or_isUnit e with hu | hu
    · rw [hg.isUnit_iff] at hu
      rw [hu, natDegree_one] at dg
      omega
    · rw [hh.isUnit_iff] at hu
      rw [hu, natDegree_one] at dh
      omega
  have hsq : IsSquare (-1 : ZMod p) ∨ IsSquare (2 : ZMod p) ∨ IsSquare (-2 : ZMod p) := by
    by_cases hp2 : p = 2
    · left
      subst hp2
      exact ⟨1, rfl⟩
    by_contra hcon
    push Not at hcon
    have h1 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd two_pos h'
      have := (Fact.out : p.Prime).two_le
      omega
    apply hcon.2.2
    have := mul_isSquare_of_not_isSquare h1 h2 hcon.1 hcon.2.1
    rwa [neg_one_mul] at this
  rcases hsq with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨s, hs⟩
  · have hC : C s * C s = -1 := by
      rw [← C_mul, ← hs]
      simp
    exact key (X ^ 2 + C s) (X ^ 2 - C s) (by monicity!) (by monicity!) (by compute_degree!)
      (by compute_degree!) (by linear_combination hC)
  · have hC : C s * C s = 2 := by
      rw [← C_mul, ← hs]
      exact map_ofNat C 2
    exact key (X ^ 2 + C s * X + 1) (X ^ 2 - C s * X + 1) (by monicity!) (by monicity!)
      (by compute_degree!) (by compute_degree!) (by linear_combination X ^ 2 * hC)
  · have hC : C s * C s = -2 := by
      rw [← C_mul, ← hs, map_neg]
      exact congrArg Neg.neg (map_ofNat C 2)
    exact key (X ^ 2 + C s * X - 1) (X ^ 2 - C s * X - 1) (by monicity!) (by monicity!)
      (by compute_degree!) (by compute_degree!) (by linear_combination X ^ 2 * hC)

end Math3.A4
