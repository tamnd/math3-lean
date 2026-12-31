/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch06Sturm

/-!
# F8 Chapter 6: all roots, and counting over a subfield

* The numbers of changes at `+∞` and at `-∞`, `rcfmVariationsTop` and `rcfmVariationsBot`.
* The number of all roots in a real closed field, `rcfm_sturm_all`.
* The chain and its signs do not change in a larger field, `rcfm_sturmChain_map`. So the number of
  roots depends only on the ordered field of the coefficients, `rcfm_sturm_line`.
-/

namespace Math3.F8

open Polynomial

universe u v w

section Infinity

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The number `V(+∞)`: the changes of sign in the list of the leading coefficients. -/
noncomputable def rcfmVariationsTop (l : List K[X]) : ℕ :=
  (l.map leadingCoeff).signVariations

/-- The number `V(-∞)`: the changes of sign in the list of the numbers `(-1)ᵈ c`, for the leading
coefficient `c` and the degree `d` of each member. -/
noncomputable def rcfmVariationsBot (l : List K[X]) : ℕ :=
  (l.map fun q => (-1) ^ q.natDegree * q.leadingCoeff).signVariations

/-- For large `|x|` a polynomial has the sign of its leading term. -/
theorem rcfm_sign_large {s : K[X]} (hs : s ≠ 0) : ∃ M : K, 0 < M ∧ ∀ x : K, M ≤ |x| →
    SignType.sign (s.eval x) = SignType.sign (x ^ s.natDegree * s.leadingCoeff) := by
  have hl : s.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hs
  rcases Nat.eq_zero_or_pos s.natDegree with h | h
  · refine ⟨1, one_pos, fun x _ => ?_⟩
    rw [h, pow_zero, one_mul]
    obtain ⟨c, hc⟩ := natDegree_eq_zero.1 h
    rw [← hc, eval_C, leadingCoeff_C]
  · have h1 : (s * C s.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hs
    have h2 : (s * C s.leadingCoeff⁻¹).natDegree = s.natDegree :=
      natDegree_mul_C (inv_ne_zero hl)
    refine ⟨rcfmRootBound (s * C s.leadingCoeff⁻¹), rcfm_rootBound_pos _, fun x hx => ?_⟩
    have h3 := (rcfm_root_bound h1 (h2.symm ▸ h)).1 x hx
    have h4 : s.eval x = (s * C s.leadingCoeff⁻¹).eval x * s.leadingCoeff := by
      rw [eval_mul, eval_C, mul_assoc, inv_mul_cancel₀ hl, mul_one]
    rw [h4, sign_mul, h3, h2, sign_mul]

/-- One bound for all members of a list. -/
theorem rcfm_sign_large_list : ∀ l : List K[X], (∀ s ∈ l, s ≠ 0) → ∃ M : K, 0 < M ∧
    ∀ s ∈ l, ∀ x : K, M ≤ |x| →
      SignType.sign (s.eval x) = SignType.sign (x ^ s.natDegree * s.leadingCoeff)
  | [], _ => ⟨1, one_pos, fun _ h => absurd h List.not_mem_nil⟩
  | t :: l, h => by
    obtain ⟨M, hM, h1⟩ := rcfm_sign_large_list l fun s hs => h s (List.mem_cons_of_mem _ hs)
    obtain ⟨N, _, h2⟩ := rcfm_sign_large (h t List.mem_cons_self)
    refine ⟨max M N, hM.trans_le (le_max_left _ _), fun s hs x hx => ?_⟩
    rcases List.mem_cons.1 hs with rfl | hs
    · exact h2 x ((le_max_right _ _).trans hx)
    · exact h1 s hs x ((le_max_left _ _).trans hx)

theorem rcfm_variations_top {l : List K[X]} {M : K} (hM : 0 < M) (h : ∀ s ∈ l, ∀ x : K, M ≤ |x| →
    SignType.sign (s.eval x) = SignType.sign (x ^ s.natDegree * s.leadingCoeff)) :
    rcfmVariations l M = rcfmVariationsTop l := by
  refine List.signVariations_congr ?_
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun s hs => ?_
  rw [Function.comp_apply, Function.comp_apply, h s hs M (le_abs_self M), sign_mul,
    sign_pos (pow_pos hM _), one_mul]

theorem rcfm_variations_bot {l : List K[X]} {M : K} (hM : 0 < M) (h : ∀ s ∈ l, ∀ x : K, M ≤ |x| →
    SignType.sign (s.eval x) = SignType.sign (x ^ s.natDegree * s.leadingCoeff)) :
    rcfmVariations l (-M) = rcfmVariationsBot l := by
  refine List.signVariations_congr ?_
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun s hs => ?_
  have h1 : (-M) ^ s.natDegree * s.leadingCoeff =
      M ^ s.natDegree * ((-1) ^ s.natDegree * s.leadingCoeff) := by
    rw [neg_pow]
    ring
  rw [Function.comp_apply, Function.comp_apply, h s hs (-M) (by rw [abs_neg]; exact le_abs_self M),
    h1, sign_mul, sign_pos (pow_pos hM _), one_mul]

end Infinity

/-- The number of all roots of `p` in a real closed field is `V(-∞) - V(+∞)`. -/
theorem rcfm_sturm_all {R : Type u} [Field R] [IsRealClosed R] [LinearOrder R]
    [IsStrictOrderedRing R] (p : R[X]) (hn : 1 ≤ p.natDegree) :
    ({r : R | p.eval r = 0}.ncard : ℤ) =
      rcfmVariationsBot (rcfmSturmChain p) - rcfmVariationsTop (rcfmSturmChain p) := by
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hn
  obtain ⟨M, hM, h⟩ := rcfm_sign_large_list (rcfmSturmChain p)
    fun s hs => ne_zero_of_mem_sturmSeq hs
  have h1 : ∀ x : R, M ≤ |x| → p.eval x ≠ 0 := by
    intro x hx
    have hx0 : x ≠ 0 := abs_pos.1 (hM.trans_le hx)
    rw [← sign_ne_zero, h p (mem_sturmSeq_self hp) x hx, sign_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ hx0) (leadingCoeff_ne_zero.2 hp)
  have h2 : {r : R | p.eval r = 0} = {r : R | r ∈ Set.Ioo (-M) M ∧ p.eval r = 0} := by
    ext r
    constructor
    · intro h3
      exact ⟨abs_lt.1 (not_le.1 fun h4 => h1 r h4 h3), h3⟩
    · exact fun h3 => h3.2
  rw [h2, rcfm_sturm p hn (neg_lt_self hM) (h1 _ (by rw [abs_neg]; exact le_abs_self M))
    (h1 _ (le_abs_self M)), rcfm_variations_top hM h, rcfm_variations_bot hM h]

section Map

variable {K : Type u} [Field K] [LinearOrder K]
variable {R : Type v} [Field R] [LinearOrder R]

/-- The chain has its members over the field of the coefficients. -/
theorem rcfm_sturmSeq_map (f : K →+* R) (p q : K[X]) :
    sturmSeq (p.map f) (q.map f) = (sturmSeq p q).map (Polynomial.map f) := by
  induction p, q using sturmSeq.induct
  next q => simp
  next p q hp ih =>
    rw [sturmSeq_cons ((Polynomial.map_ne_zero_iff f.injective).2 hp), sturmSeq_cons hp,
      List.map_cons, ← ih, map_mod, Polynomial.map_neg]

theorem rcfm_sturmChain_map (f : K →+* R) (p : K[X]) :
    rcfmSturmChain (p.map f) = (rcfmSturmChain p).map (Polynomial.map f) := by
  rw [rcfmSturmChain, derivative_map, rcfm_sturmSeq_map, rcfmSturmChain]

theorem rcfm_sign_map {f : K →+* R} (hf : StrictMono f) (x : K) :
    SignType.sign (f x) = SignType.sign x := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [sign_neg h, sign_neg (by simpa only [map_zero] using hf h)]
  · rw [h, map_zero, sign_zero, sign_zero]
  · rw [sign_pos h, sign_pos (by simpa only [map_zero] using hf h)]

theorem rcfm_variations_map {f : K →+* R} (hf : StrictMono f) (l : List K[X]) (x : K) :
    rcfmVariations (l.map (Polynomial.map f)) (f x) = rcfmVariations l x := by
  refine List.signVariations_congr ?_
  rw [List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  rw [eval_map_apply, rcfm_sign_map hf]

theorem rcfm_variationsTop_map {f : K →+* R} (hf : StrictMono f) (l : List K[X]) :
    rcfmVariationsTop (l.map (Polynomial.map f)) = rcfmVariationsTop l := by
  refine List.signVariations_congr ?_
  rw [List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  rw [leadingCoeff_map, rcfm_sign_map hf]

theorem rcfm_variationsBot_map {f : K →+* R} (hf : StrictMono f) (l : List K[X]) :
    rcfmVariationsBot (l.map (Polynomial.map f)) = rcfmVariationsBot l := by
  refine List.signVariations_congr ?_
  rw [List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp_apply]
  have h : (-1) ^ (s.map f).natDegree * (s.map f).leadingCoeff =
      f ((-1) ^ s.natDegree * s.leadingCoeff) := by
    rw [natDegree_map, leadingCoeff_map, map_mul, map_pow, map_neg, map_one]
  rw [h, rcfm_sign_map hf]

variable [IsRealClosed R] [IsStrictOrderedRing R]

/-- The number of roots between two elements of a subfield, by the chain over the subfield. -/
theorem rcfm_sturm_sub {f : K →+* R} (hf : StrictMono f) (p : K[X]) (hn : 1 ≤ p.natDegree)
    {a b : K} (hab : a < b) (h : p.eval a * p.eval b ≠ 0) :
    ({r : R | r ∈ Set.Ioo (f a) (f b) ∧ p.eval₂ f r = 0}.ncard : ℤ) =
      rcfmVariations (rcfmSturmChain p) a - rcfmVariations (rcfmSturmChain p) b := by
  have h1 : ∀ c, p.eval c ≠ 0 → (p.map f).eval (f c) ≠ 0 := fun c hc => by
    rw [eval_map_apply]
    exact (map_ne_zero f).2 hc
  have h2 := rcfm_sturm (p.map f) (by rwa [natDegree_map]) (hf hab) (h1 a (left_ne_zero_of_mul h))
    (h1 b (right_ne_zero_of_mul h))
  rw [rcfm_sturmChain_map, rcfm_variations_map hf, rcfm_variations_map hf] at h2
  simpa only [eval_map] using h2

/-- The number of all roots, by the chain over the subfield. -/
theorem rcfm_sturm_sub_all {f : K →+* R} (hf : StrictMono f) (p : K[X]) (hn : 1 ≤ p.natDegree) :
    ({r : R | p.eval₂ f r = 0}.ncard : ℤ) =
      rcfmVariationsBot (rcfmSturmChain p) - rcfmVariationsTop (rcfmSturmChain p) := by
  have h2 := rcfm_sturm_all (p.map f) (by rwa [natDegree_map])
  rw [rcfm_sturmChain_map, rcfm_variationsBot_map hf, rcfm_variationsTop_map hf] at h2
  simpa only [eval_map] using h2

end Map

/-- **All roots, and counting over a subfield.** "Let `p ∈ R[x]` have degree `≥ 1`, where `R` is
real closed. 1. The number of different roots of `p` in `R` is `V(-∞) - V(+∞)`. 2. Let `K ⊆ R` be a
subfield with the order of `R`, and let `p ∈ K[x]`. Let `R'` be another real closed field that
contains `K` with the same order on `K`. For `a < b` in `K` with `p(a) p(b) ≠ 0`, the number of
roots of `p` in `(a, b)` is the same in `R` and in `R'`. So is the number of all roots."

In Lean: `V(-∞)` and `V(+∞)` are `rcfmVariationsBot` and `rcfmVariationsTop` of the Sturm chain. The
subfield `K` is an ordered field with a homomorphism to `R` and one to `R'` that preserve `<`. -/
@[book "cor:rcfm-sturm-line"]
theorem rcfm_sturm_line {R : Type u} [Field R] [IsRealClosed R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    (∀ p : R[X], 1 ≤ p.natDegree → ({r : R | p.eval r = 0}.ncard : ℤ) =
      rcfmVariationsBot (rcfmSturmChain p) - rcfmVariationsTop (rcfmSturmChain p)) ∧
    ∀ (K : Type v) [Field K] [LinearOrder K] (R' : Type w) [Field R'] [IsRealClosed R']
      [LinearOrder R'] [IsStrictOrderedRing R'] (f : K →+* R) (f' : K →+* R'),
      StrictMono f → StrictMono f' → ∀ p : K[X], 1 ≤ p.natDegree →
        (∀ a b : K, a < b → p.eval a * p.eval b ≠ 0 →
          {r : R | r ∈ Set.Ioo (f a) (f b) ∧ p.eval₂ f r = 0}.ncard =
            {r : R' | r ∈ Set.Ioo (f' a) (f' b) ∧ p.eval₂ f' r = 0}.ncard) ∧
        {r : R | p.eval₂ f r = 0}.ncard = {r : R' | p.eval₂ f' r = 0}.ncard := by
  refine ⟨rcfm_sturm_all, fun K _ _ R' _ _ _ _ f f' hf hf' p hn => ⟨fun a b hab h => ?_, ?_⟩⟩
  · have h1 := (rcfm_sturm_sub hf p hn hab h).trans (rcfm_sturm_sub hf' p hn hab h).symm
    exact_mod_cast h1
  · have h1 := (rcfm_sturm_sub_all hf p hn).trans (rcfm_sturm_sub_all hf' p hn).symm
    exact_mod_cast h1

end Math3.F8
