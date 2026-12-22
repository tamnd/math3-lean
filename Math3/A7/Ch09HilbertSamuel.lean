/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Module.GradedModule
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.GradedAlgebra.FiniteType
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule
import Mathlib.RingTheory.GradedAlgebra.Noetherian
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.HilbertPoly
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.Topology.Algebra.Order.Polynomial
import Math3.A7.Ch07PrincipalIdealTheorem
import Math3.A7.Ch08Completion

/-!
# A7 Chapter 9: Hilbert-Samuel functions and the dimension theorem

The statements of Chapter 9 of A7 Commutative Algebra. A graded ring is Mathlib's `GradedRing` for a
family of additive subgroups with index in `ℕ`. The associated graded ring of an ideal is a quotient
of the Rees algebra, as in Chapter 8. A length is `Module.length`, as a natural number. A
Hilbert-Samuel polynomial has rational coefficients. Its degree is an element of `WithBot ℕ`, and
the zero polynomial has the degree `⊥`.

All the statements of the chapter with a label are stated here.
-/

namespace Math3.A7

open Polynomial

universe u v w

/-! ### Polynomials for large arguments -/

/-- The function `h` agrees with the polynomial `P` for all large arguments. -/
def HsamEventually (h : ℕ → ℚ) (P : ℚ[X]) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, h n = P.eval (n : ℚ)

theorem hsam_eventually_unique {h : ℕ → ℚ} {P Q : ℚ[X]} (hP : HsamEventually h P)
    (hQ : HsamEventually h Q) : P = Q := by
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hb⟩ := hQ
  refine Polynomial.eq_of_infinite_eval_eq P Q (Set.Infinite.mono ?_
    ((Set.Ici_infinite (max a b)).image (Nat.cast_injective (R := ℚ)).injOn))
  rintro _ ⟨n, hn, rfl⟩
  have hn' : max a b ≤ n := hn
  exact (ha n (le_of_max_le_left hn')).symm.trans (hb n (le_of_max_le_right hn'))

theorem hsam_leadingCoeff_nonneg {P : ℚ[X]} (h : ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 ≤ P.eval (n : ℚ)) :
    0 ≤ P.leadingCoeff := by
  obtain ⟨n₀, h⟩ := h
  by_contra hc
  push Not at hc
  have hP : 0 < (-P).leadingCoeff := by rw [leadingCoeff_neg]; linarith
  have key : ∃ n : ℕ, n₀ ≤ n ∧ 0 < (-P).eval (n : ℚ) := by
    rcases eq_or_ne ((-P).natDegree) 0 with h0 | h0
    · refine ⟨n₀, le_rfl, ?_⟩
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, eval_C]
      rwa [leadingCoeff, h0] at hP
    · have ht := ((-P).tendsto_atTop_of_leadingCoeff_nonneg
        (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h0)) hP.le).comp
        (tendsto_natCast_atTop_atTop (R := ℚ))
      obtain ⟨n, hn⟩ :=
        ((ht.eventually_gt_atTop 0).and (Filter.eventually_ge_atTop n₀)).exists
      exact ⟨n, hn.2, hn.1⟩
  obtain ⟨n, hn, hn'⟩ := key
  have := h n hn
  rw [eval_neg] at hn'
  linarith

theorem hsam_coeff_nonneg {P : ℚ[X]} {d : ℕ} (hd : P.degree ≤ d)
    (h : ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 ≤ P.eval (n : ℚ)) : 0 ≤ P.coeff d := by
  rcases (natDegree_le_of_degree_le hd).eq_or_lt with h1 | h1
  · rw [← h1]
    exact hsam_leadingCoeff_nonneg h
  · rw [coeff_eq_zero_of_natDegree_lt h1]

theorem hsam_degree_le {P Q : ℚ[X]}
    (h : ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 ≤ P.eval (n : ℚ) ∧ P.eval (n : ℚ) ≤ Q.eval (n : ℚ)) :
    P.degree ≤ Q.degree := by
  obtain ⟨n₀, h⟩ := h
  by_contra hc
  push Not at hc
  have h1 := hsam_leadingCoeff_nonneg ⟨n₀, fun n hn => (h n hn).1⟩
  have h2 : 0 ≤ (Q - P).leadingCoeff := hsam_leadingCoeff_nonneg ⟨n₀, fun n hn => by
    rw [eval_sub]; linarith [(h n hn).2]⟩
  rw [leadingCoeff_sub_of_degree_lt' hc] at h2
  have h3 : P.leadingCoeff = 0 := by linarith
  rw [leadingCoeff_eq_zero] at h3
  rw [h3, degree_zero] at hc
  exact not_lt_bot hc

theorem hsam_shift {P : ℚ[X]} (hP : P ≠ 0) (c : ℚ) :
    (P - P.comp (X - C c)).degree < P.degree := by
  have h1 : (P.comp (X - C c)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_X_sub_C, mul_one]
  have h2 : (P.comp (X - C c)).leadingCoeff = P.leadingCoeff := by
    rw [leadingCoeff_comp (by rw [natDegree_X_sub_C]; exact one_ne_zero), leadingCoeff_X_sub_C,
      one_pow, mul_one]
  have h3 : P.comp (X - C c) ≠ 0 := by
    rw [← leadingCoeff_ne_zero, h2]
    exact leadingCoeff_ne_zero.mpr hP
  exact degree_sub_lt_left (by rw [degree_eq_natDegree hP, degree_eq_natDegree h3, h1]) hP h2.symm

theorem hsam_antidifference (p : ℚ[X]) (hp : p ≠ 0) :
    ∃ P : ℚ[X], P.natDegree = p.natDegree + 1 ∧
      ∀ x : ℚ, P.eval (x + 1) - P.eval x = p.eval x := by
  refine ⟨∑ k ∈ Finset.range (p.natDegree + 1),
    C (p.coeff k / (k + 1 : ℚ)) * Polynomial.bernoulli (k + 1), ?_, fun x => ?_⟩
  · refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [Finset.mem_range] at hk
      refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
      rw [coeff_bernoulli, ite_eq_right (by omega)]
    · rw [finsetSum_coeff, Finset.sum_eq_single p.natDegree]
      · rw [coeff_C_mul, coeff_bernoulli, ite_eq_left le_rfl, Nat.sub_self, Nat.choose_self]
        have h2 : (p.natDegree + 1 : ℚ) ≠ 0 := by positivity
        simpa using ⟨hp, h2⟩
      · intro k hk hne
        rw [Finset.mem_range] at hk
        rw [coeff_C_mul, coeff_bernoulli, ite_eq_right (by omega), mul_zero]
      · intro h
        exact absurd (Finset.self_mem_range_succ _) h
  · rw [eval_finsetSum, eval_finsetSum, ← Finset.sum_sub_distrib, eval_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eval_mul, eval_C]
    rw [add_comm x 1, bernoulli_eval_one_add]
    have h2 : (k + 1 : ℚ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- **Summing a polynomial.** Let `h` be a function from the integers `n ≥ 0` to `ℤ`, and suppose
that `h(n + 1) - h(n)` is a polynomial of degree `e` for large `n`. Then `h` is a polynomial for
large `n`. Its degree is `e + 1` if `e ≥ 0`, and at most `0` if `e = -∞`. -/
@[book "lem:hsam-difference"]
theorem hsam_difference (h : ℕ → ℤ) (p : ℚ[X])
    (hp : HsamEventually (fun n => (h (n + 1) - h n : ℤ)) p) :
    ∃ P : ℚ[X], HsamEventually (fun n => h n) P ∧
      (p ≠ 0 → P.degree = p.degree + 1) ∧ (p = 0 → P.degree ≤ 0) := by
  obtain ⟨n₀, hn₀⟩ := hp
  obtain ⟨Q, hQ, hQd⟩ : ∃ Q : ℚ[X], (∀ x : ℚ, Q.eval (x + 1) - Q.eval x = p.eval x) ∧
      ∀ c : ℚ, (p ≠ 0 → (Q + C c).degree = p.degree + 1) ∧ (p = 0 → (Q + C c).degree ≤ 0) := by
    rcases eq_or_ne p 0 with rfl | h0
    · exact ⟨0, by simp, fun c => ⟨fun h => absurd rfl h, fun _ => by
        rw [zero_add]; exact degree_C_le⟩⟩
    · obtain ⟨Q, h1, h2⟩ := hsam_antidifference p h0
      refine ⟨Q, h2, fun c => ⟨fun _ => ?_, fun h => absurd h h0⟩⟩
      have h3 : (Q + C c).natDegree = p.natDegree + 1 := by rw [natDegree_add_C, h1]
      have h4 : Q + C c ≠ 0 := by
        intro h
        rw [h, natDegree_zero] at h3
        omega
      rw [degree_eq_natDegree h4, h3, degree_eq_natDegree h0]
      rfl
  refine ⟨Q + C (h n₀ - Q.eval (n₀ : ℚ)), ⟨n₀, fun n hn => ?_⟩, hQd _⟩
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h1 := hn₀ n hn
    have h2 := hQ n
    simp only [eval_add, eval_C] at ih ⊢
    push_cast at h1 ⊢
    linarith

theorem hsam_series_eventually {H : ℕ → ℕ} {r : ℕ} {N : ℤ[X]}
    (h : (1 - PowerSeries.X) ^ r * PowerSeries.mk (fun n => (H n : ℤ)) = (N : PowerSeries ℤ)) :
    HsamEventually (fun n => H n) (hilbertPoly (N.map (Int.castRingHom ℚ)) r) := by
  have h1 := congrArg (PowerSeries.map (Int.castRingHom ℚ)) h
  have h2 : PowerSeries.map (Int.castRingHom ℚ) (PowerSeries.mk (fun n => (H n : ℤ))) =
      PowerSeries.mk (fun n => (H n : ℚ)) := by
    ext n
    simp
  rw [map_mul, map_pow, map_sub, map_one, PowerSeries.map_X, h2, ← Polynomial.polynomial_map_coe,
    ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow] at h1
  have h3 : PowerSeries.mk (fun n => (H n : ℚ)) =
      (N.map (Int.castRingHom ℚ) : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ r).val := by
    rw [← h1, mul_comm, ← mul_assoc, (PowerSeries.invOneSubPow ℚ r).val_inv, one_mul]
  refine ⟨(N.map (Int.castRingHom ℚ)).natDegree + 1, fun n hn => ?_⟩
  rw [← coeff_mul_invOneSubPow_eq_hilbertPoly_eval r (Nat.lt_of_succ_le hn), ← h3,
    PowerSeries.coeff_mk]

theorem hsam_hilbertPoly_natDegree (p : ℚ[X]) (d : ℕ) : (hilbertPoly p (d + 1)).natDegree ≤ d := by
  rw [hilbertPoly_succ]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (natDegree_smul_le _ _).trans (natDegree_preHilbertPoly ℚ d i).le

theorem hsam_hilbertPoly_coeff (p : ℚ[X]) (d : ℕ) :
    (hilbertPoly p (d + 1)).coeff d = p.eval 1 / (d.factorial : ℚ) := by
  rw [hilbertPoly_succ, finsetSum_coeff, eval_eq_sum, Polynomial.sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, coeff_preHilbertPoly_self, one_pow, mul_one, smul_eq_mul,
    div_eq_mul_inv]

/-! ### Hilbert's theorem for families of modules -/

/-- Families of submodules `N_n ⊆ M_n` that are stable under the maps `X_i : M_n → M_{n+1}`. -/
abbrev HsamFamily {B : Type u} [CommRing B] {M : ℕ → Type v} [∀ n, AddCommGroup (M n)]
    [∀ n, Module B (M n)] {r : ℕ} (x : Fin r → ∀ n, M n →ₗ[B] M (n + 1)) : Type v :=
  { N : ∀ n, Submodule B (M n) // ∀ i n, (N n).map (x i n) ≤ N (n + 1) }

theorem hsam_exact_sum {K M M' C : ℕ∞} (hM : M ≠ ⊤) (hM' : M' ≠ ⊤) {R : ℕ∞}
    (h1 : M = K + R) (h2 : M' = R + C) :
    (M'.toNat : ℤ) - M.toNat = C.toNat - K.toNat := by
  subst h1 h2
  have hK : K ≠ ⊤ := fun h => hM (by rw [h, top_add])
  have hR : R ≠ ⊤ := fun h => hM (by rw [h, add_top])
  have hC : C ≠ ⊤ := fun h => hM' (by rw [h, add_top])
  rw [ENat.toNat_add hK hR, ENat.toNat_add hR hC]
  push_cast
  ring

/-- The images of the maps `y`, with the zero submodule in degree `0`. -/
def hsamRange {B : Type u} [CommRing B] {M : ℕ → Type v} [∀ n, AddCommGroup (M n)]
    [∀ n, Module B (M n)] (y : ∀ n, M n →ₗ[B] M (n + 1)) : ∀ n, Submodule B (M n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (y n)

theorem hsam_family {B : Type u} [CommRing B] (r : ℕ) :
    ∀ (M : ℕ → Type v) [∀ n, AddCommGroup (M n)] [∀ n, Module B (M n)]
      (x : Fin r → ∀ n, M n →ₗ[B] M (n + 1))
      (_ : ∀ i j n m, x i (n + 1) (x j n m) = x j (n + 1) (x i n m))
      (_ : ∀ n, Module.length B (M n) ≠ ⊤) (_ : WellFoundedGT (HsamFamily x)),
      ∃ N : ℤ[X], (1 - PowerSeries.X) ^ r *
        PowerSeries.mk (fun n => ((Module.length B (M n)).toNat : ℤ)) = (N : PowerSeries ℤ) := by
  induction r with
  | zero =>
    intro M _ _ x _ _ hw
    let f : ℕ →o HsamFamily x :=
      { toFun := fun m => ⟨fun n => if n ≤ m then ⊤ else ⊥, fun i => i.elim0⟩
        monotone' := fun a b hab n => by
          change (if n ≤ a then ⊤ else ⊥) ≤ (if n ≤ b then ⊤ else ⊥)
          by_cases h : n ≤ a
          · rw [ite_eq_left h, ite_eq_left (h.trans hab)]
          · rw [ite_eq_right h]
            exact bot_le }
    obtain ⟨m, hm⟩ := WellFoundedGT.monotone_chain_condition f
    have h0 : ∀ n, m < n → Module.length B (M n) = 0 := by
      intro n hn
      have h1 := congrFun (congrArg Subtype.val (hm n hn.le)) n
      change (if n ≤ m then ⊤ else ⊥) = (if n ≤ n then ⊤ else ⊥) at h1
      rw [ite_eq_right (by omega), ite_eq_left le_rfl] at h1
      rw [Module.length_eq_zero_iff]
      exact (Submodule.subsingleton_iff B).mp (subsingleton_of_bot_eq_top h1)
    refine ⟨PowerSeries.trunc (m + 1)
      (PowerSeries.mk fun n => ((Module.length B (M n)).toNat : ℤ)), ?_⟩
    ext n
    rw [pow_zero, one_mul, Polynomial.coeff_coe, PowerSeries.coeff_trunc, PowerSeries.coeff_mk]
    split_ifs with h
    · rfl
    · rw [h0 n (by omega)]
      rfl
  | succ r ih =>
    intro M _ _ x hc hf hw
    let y : ∀ n, M n →ₗ[B] M (n + 1) := x (Fin.last r)
    let K : ∀ n, Submodule B (M n) := fun n => LinearMap.ker (y n)
    let D : ∀ n, Submodule B (M n) := hsamRange y
    have hK : ∀ (i : Fin r) n, ∀ m ∈ K n, x i.castSucc n m ∈ K (n + 1) := by
      intro i n m hm
      have hm' : x (Fin.last r) n m = 0 := hm
      change x (Fin.last r) (n + 1) (x i.castSucc n m) = 0
      rw [hc, hm', map_zero]
    have hD : ∀ (i : Fin r) n, D n ≤ (D (n + 1)).comap (x i.castSucc n) := by
      intro i n
      cases n with
      | zero => exact bot_le
      | succ n =>
        rintro _ ⟨m, rfl⟩
        exact ⟨x i.castSucc n m, hc _ _ _ _⟩
    let xK : Fin r → ∀ n, K n →ₗ[B] K (n + 1) := fun i n => (x i.castSucc n).restrict (hK i n)
    let xC : Fin r → ∀ n, (M n ⧸ D n) →ₗ[B] (M (n + 1) ⧸ D (n + 1)) := fun i n =>
      (D n).mapQ (D (n + 1)) (x i.castSucc n) (hD i n)
    have hKf : ∀ n, Module.length B (K n) ≠ ⊤ := fun n => ne_top_of_le_ne_top (hf n)
      (Module.length_le_of_injective (K n).subtype (Submodule.subtype_injective _))
    have hCf : ∀ n, Module.length B (M n ⧸ D n) ≠ ⊤ := fun n => ne_top_of_le_ne_top (hf n)
      (Module.length_le_of_surjective (D n).mkQ (Submodule.mkQ_surjective _))
    obtain ⟨NK, hNK⟩ := ih (fun n => K n) xK
      (fun i j n m => Subtype.ext (hc i.castSucc j.castSucc n m)) hKf (by
        let g : HsamFamily xK → HsamFamily x := fun N =>
          ⟨fun n => (N.1 n).map (K n).subtype, by
            intro i n
            rintro _ ⟨_, ⟨m, hm, rfl⟩, rfl⟩
            refine Fin.lastCases ?_ (fun j => ?_) i
            · have : x (Fin.last r) n (m : M n) = 0 := m.2
              change x (Fin.last r) n (m : M n) ∈ _
              rw [this]
              exact Submodule.zero_mem _
            · exact ⟨xK j n m, N.2 j n ⟨m, hm, rfl⟩, rfl⟩⟩
        have hg : Monotone g := fun N N' h n => Submodule.map_mono (h n)
        have hi : Function.Injective g := fun N N' h => Subtype.ext (funext fun n =>
          Submodule.map_injective_of_injective (Submodule.subtype_injective _)
            (congrFun (congrArg Subtype.val h) n))
        exact (hg.strictMono_of_injective hi).wellFoundedGT)
    obtain ⟨NC, hNC⟩ := ih (fun n => M n ⧸ D n) xC
      (fun i j n m => by
        obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
        exact congrArg (D (n + 1 + 1)).mkQ (hc i.castSucc j.castSucc n m)) hCf (by
        let g : HsamFamily xC → HsamFamily x := fun N =>
          ⟨fun n => (N.1 n).comap (D n).mkQ, by
            intro i n
            rintro _ ⟨m, hm, rfl⟩
            refine Fin.lastCases ?_ (fun j => ?_) i
            · have : (D (n + 1)).mkQ (x (Fin.last r) n m) = 0 :=
                (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, rfl⟩
              change (D (n + 1)).mkQ (x (Fin.last r) n m) ∈ N.1 (n + 1)
              rw [this]
              exact Submodule.zero_mem _
            · exact N.2 j n ⟨(D n).mkQ m, hm, rfl⟩⟩
        have hg : Monotone g := fun N N' h n => Submodule.comap_mono (h n)
        have hi : Function.Injective g := fun N N' h => Subtype.ext (funext fun n =>
          Submodule.comap_injective_of_surjective (Submodule.mkQ_surjective _)
            (congrFun (congrArg Subtype.val h) n))
        exact (hg.strictMono_of_injective hi).wellFoundedGT)
    refine ⟨NC - X * NK, ?_⟩
    have key : (1 - PowerSeries.X) * PowerSeries.mk
        (fun n => ((Module.length B (M n)).toNat : ℤ)) =
        PowerSeries.mk (fun n => ((Module.length B (M n ⧸ D n)).toNat : ℤ)) -
          PowerSeries.X * PowerSeries.mk (fun n => ((Module.length B (K n)).toNat : ℤ)) := by
      ext n
      rw [sub_mul, one_mul, map_sub, map_sub]
      cases n with
      | zero =>
        rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mk,
          PowerSeries.coeff_mk, ((D 0).quotEquivOfEqBot rfl).length_eq]
      | succ n =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
          PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        refine hsam_exact_sum (hf n) (hf (n + 1)) (R := Module.length B (LinearMap.range (y n)))
          ?_ ?_
        · exact Module.length_eq_add_of_exact (K n).subtype (y n).rangeRestrict
            (Submodule.subtype_injective _) (y n).surjective_rangeRestrict
            (by
              intro m
              rw [← LinearMap.mem_ker, LinearMap.ker_rangeRestrict]
              simp [K])
        · exact Module.length_eq_add_of_exact (LinearMap.range (y n)).subtype
            (LinearMap.range (y n)).mkQ (Submodule.subtype_injective _)
            (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
    rw [pow_succ, mul_assoc, key, mul_sub, hNC, mul_left_comm, hNK, Polynomial.coe_sub,
      Polynomial.coe_mul, Polynomial.coe_X]

/-! ### Graded rings and graded modules -/

section Component

variable {M : Type v} [AddCommGroup M] (ℳ : ℕ → AddSubgroup M) [DirectSum.Decomposition ℳ]

/-- The part of degree `n` of an element. -/
def hsamComp (n : ℕ) : M →+ M where
  toFun m := (DirectSum.decompose ℳ m n : M)
  map_zero' := by simp
  map_add' a b := by simp

theorem hsam_comp_mem (n : ℕ) (m : M) : hsamComp ℳ n m ∈ ℳ n :=
  (DirectSum.decompose ℳ m n).2

theorem hsam_comp_same {n : ℕ} {m : M} (hm : m ∈ ℳ n) : hsamComp ℳ n m = m :=
  DirectSum.decompose_of_mem_same ℳ hm

theorem hsam_comp_ne {n k : ℕ} {m : M} (hm : m ∈ ℳ n) (h : n ≠ k) : hsamComp ℳ k m = 0 :=
  DirectSum.decompose_of_mem_ne ℳ hm h

end Component

section Graded

/-- A graded ring is a ring `S` with additive subgroups `S_0, S_1, S_2, ...` such that `S` is the
direct sum of the `S_n` and `S_m S_n ⊆ S_{m+n}` for all `m, n ≥ 0`. The elements of `S_n` are
homogeneous of degree `n`.

In Lean: Mathlib's `GradedRing` for a family of additive subgroups with index in `ℕ`. The property
"generated in degree 1" is `HsamGeneratedInDegreeOne`. -/
@[book "def:hsam-graded-ring"]
abbrev HsamGradedRing {S : Type u} [CommRing S] (𝒜 : ℕ → AddSubgroup S) : Type u :=
  GradedRing 𝒜

variable {S : Type u} [CommRing S] (𝒜 : ℕ → AddSubgroup S) [GradedRing 𝒜]

/-- The ring `S` is generated in degree `1`: every element of `S` is a polynomial in elements of
`S_1` with coefficients in `S_0`. -/
def HsamGeneratedInDegreeOne : Prop :=
  Algebra.adjoin (SetLike.GradeZero.subring 𝒜) (𝒜 1 : Set S) = ⊤

/-- Let `S` be a graded ring. A graded module over `S` is an `S`-module `M` with additive subgroups
`M_0, M_1, ...` such that `M` is the direct sum of the `M_n` and `S_m M_n ⊆ M_{m+n}` for all
`m, n ≥ 0`. A submodule `N` is graded if it is the sum of the `N ∩ M_n`.

In Lean: the two conditions are Mathlib's `DirectSum.Decomposition` and `SetLike.GradedSMul`. A
graded submodule is Mathlib's `Submodule.IsHomogeneous`. -/
@[book "def:hsam-graded-module"]
class HsamGradedModule {M : Type v} [AddCommGroup M] [Module S M] (ℳ : ℕ → AddSubgroup M) extends
  DirectSum.Decomposition ℳ, SetLike.GradedSMul 𝒜 ℳ

/-- A homogeneous ideal of a graded ring `S` is an ideal `I` that contains the homogeneous parts of
each of its elements, so `I` is the direct sum of the `I ∩ S_n`.

In Lean: Mathlib's `Ideal.IsHomogeneous`. -/
@[book "def:hsam-homogeneous"]
abbrev HsamHomogeneous (I : Ideal S) : Prop :=
  I.IsHomogeneous 𝒜

variable {M : Type v} [AddCommGroup M] [Module S M] (ℳ : ℕ → AddSubgroup M) [HsamGradedModule 𝒜 ℳ]

/-- The part `M_n` as a module over the ring `S_0`. -/
def hsamPiece (n : ℕ) : Submodule (SetLike.GradeZero.subring 𝒜) M where
  carrier := ℳ n
  zero_mem' := (ℳ n).zero_mem
  add_mem' := (ℳ n).add_mem
  smul_mem' c m hm := by
    have h := SetLike.GradedSMul.smul_mem (A := 𝒜) (B := ℳ) c.2 hm
    rwa [zero_vadd] at h

omit [GradedRing 𝒜] in
theorem hsam_comp_smul {j : ℕ} {s : S} (hs : s ∈ 𝒜 j) (k : ℕ) (m : M) :
    hsamComp ℳ k (s • m) = if j ≤ k then s • hsamComp ℳ (k - j) m else 0 := by
  induction m using DirectSum.Decomposition.inductionOn ℳ with
  | zero => simp
  | @homogeneous i m =>
    have h : s • (m : M) ∈ ℳ (j + i) := SetLike.GradedSMul.smul_mem (A := 𝒜) (B := ℳ) hs m.2
    split_ifs with hk
    · by_cases hi : i = k - j
      · rw [hsam_comp_same ℳ (hi ▸ m.2 : (m : M) ∈ ℳ (k - j)),
          hsam_comp_same ℳ (show s • (m : M) ∈ ℳ k from by
            rwa [show k = j + i by omega])]
      · rw [hsam_comp_ne ℳ h (by omega), hsam_comp_ne ℳ m.2 hi, smul_zero]
    · exact hsam_comp_ne ℳ h (by omega)
  | add a b ha hb =>
    rw [smul_add, map_add, ha, hb, map_add]
    split_ifs
    · rw [smul_add]
    · rw [add_zero]

theorem hsam_piece_noetherian [IsNoetherian S M] (n : ℕ) :
    IsNoetherian (SetLike.GradeZero.subring 𝒜) (hsamPiece 𝒜 ℳ n) := by
  let P := hsamPiece 𝒜 ℳ n
  let g : Submodule (SetLike.GradeZero.subring 𝒜) P → Submodule S M := fun L =>
    { carrier := {m | (∀ k < n, hsamComp ℳ k m = 0) ∧ hsamComp ℳ n m ∈ L.map P.subtype}
      zero_mem' := ⟨fun k _ => map_zero _, by rw [map_zero]; exact zero_mem _⟩
      add_mem' := fun {a b} ha hb => ⟨fun k hk => by
        rw [map_add, ha.1 k hk, hb.1 k hk, add_zero], by
        rw [map_add]; exact add_mem ha.2 hb.2⟩
      smul_mem' := fun s m hm => by
        induction s using DirectSum.Decomposition.inductionOn 𝒜 with
        | zero =>
          rw [zero_smul]
          exact ⟨fun k _ => map_zero _, by rw [map_zero]; exact zero_mem _⟩
        | @homogeneous j s =>
          constructor
          · intro k hk
            rw [hsam_comp_smul 𝒜 ℳ s.2]
            split_ifs
            · rw [hm.1 _ (by omega), smul_zero]
            · rfl
          · rw [hsam_comp_smul 𝒜 ℳ s.2]
            split_ifs
            · rcases Nat.eq_zero_or_pos j with rfl | hj
              · exact Submodule.smul_mem _ (⟨s.1, s.2⟩ : SetLike.GradeZero.subring 𝒜) hm.2
              · rw [hm.1 _ (by omega), smul_zero]
                exact zero_mem _
            · exact zero_mem _
        | add a b ha hb =>
          rw [add_smul]
          exact ⟨fun k hk => by rw [map_add, ha.1 k hk, hb.1 k hk, add_zero], by
            rw [map_add]; exact add_mem ha.2 hb.2⟩ }
  have hmem : ∀ L (m : P), (m : M) ∈ g L ↔ m ∈ L := by
    intro L m
    have h1 : hsamComp ℳ n (m : M) = m := hsam_comp_same ℳ m.2
    constructor
    · rintro ⟨-, h⟩
      rw [h1] at h
      obtain ⟨m', h, h'⟩ := h
      rwa [← Subtype.ext h']
    · intro h
      refine ⟨fun k hk => hsam_comp_ne ℳ m.2 (by omega), ?_⟩
      rw [h1]
      exact ⟨m, h, rfl⟩
  have hg : Monotone g := fun L L' h m hm => ⟨hm.1, Submodule.map_mono h hm.2⟩
  have hi : Function.Injective g := fun L L' h => by
    ext m
    rw [← hmem, h, hmem]
  exact isNoetherian_iff.mpr (hg.strictMono_of_injective hi).wellFoundedGT

instance hsam_self : HsamGradedModule 𝒜 𝒜 where
  smul_mem := by
    intro _ _ _ _ ha hb
    exact SetLike.mul_mem_graded ha hb

theorem hsam_finiteType [IsNoetherianRing S] :
    Algebra.FiniteType (SetLike.GradeZero.subring 𝒜) S := by
  classical
  let s : Set S := {a | ∃ d, 0 < d ∧ a ∈ 𝒜 d}
  obtain ⟨T, hT, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset s).mp
    (IsNoetherian.noetherian (Submodule.span S s))
  refine ⟨⟨T, ?_⟩⟩
  have key : ∀ n, ∀ a ∈ 𝒜 n, a ∈ Algebra.adjoin (SetLike.GradeZero.subring 𝒜) (T : Set S) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a ha
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Subalgebra.algebraMap_mem _ (⟨a, ha⟩ : SetLike.GradeZero.subring 𝒜)
      · have h1 : a ∈ Submodule.span S (T : Set S) := by
          rw [← hspan]
          exact Submodule.subset_span ⟨n, hn, ha⟩
        obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp h1
        rw [← hsam_comp_same 𝒜 ha, ← hc, map_sum]
        refine Subalgebra.sum_mem _ fun t ht => ?_
        obtain ⟨d, hd, htd⟩ := hT ht
        rw [smul_eq_mul, mul_comm, ← smul_eq_mul, hsam_comp_smul 𝒜 𝒜 htd]
        split_ifs
        · exact Subalgebra.mul_mem _ (Algebra.subset_adjoin ht)
            (ih (n - d) (by omega) _ (hsam_comp_mem 𝒜 _ _))
        · exact Subalgebra.zero_mem _
  rw [eq_top_iff]
  rintro a -
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => exact Subalgebra.zero_mem _
  | @homogeneous i a => exact key i a a.2
  | add a b ha hb => exact Subalgebra.add_mem _ ha hb

/-- **Proposition (Noetherian graded rings).** Let `S` be a graded ring.

1. `S` is Noetherian if and only if `S_0` is Noetherian and `S` is generated as an `S_0`-algebra by
   finitely many elements.
2. If `S` is Noetherian and `M` is a finitely generated graded `S`-module, then each `M_n` is a
   finitely generated `S_0`-module. -/
@[book "prop:hsam-graded-noetherian"]
theorem hsam_graded_noetherian :
    (IsNoetherianRing S ↔ IsNoetherianRing (SetLike.GradeZero.subring 𝒜) ∧
      Algebra.FiniteType (SetLike.GradeZero.subring 𝒜) S) ∧
    ∀ [IsNoetherianRing S] [Module.Finite S M] (n : ℕ),
      Module.Finite (SetLike.GradeZero.subring 𝒜) (hsamPiece 𝒜 ℳ n) := by
  refine ⟨⟨fun h => ⟨?_, ?_⟩, fun ⟨_, _⟩ =>
    Algebra.FiniteType.isNoetherianRing (SetLike.GradeZero.subring 𝒜) S⟩, fun n => ?_⟩
  · exact GradedRing.GradeZero.isNoetherianRing 𝒜
  · exact hsam_finiteType 𝒜
  · have := hsam_piece_noetherian 𝒜 ℳ n
    infer_instance

/-- The Hilbert function `H_M(n)` of a graded module `M` is the length of the `S_0`-module `M_n`,
for `n ≥ 0`. The Hilbert series of `M` is the power series with these coefficients.

In Lean: `S` is a Noetherian graded ring with `S_0` Artinian and `M` is finitely generated in the
book, and then the lengths are finite. An infinite length has the value `0` here. -/
@[book "def:hsam-hilbert-function"]
noncomputable def hsamHilbert (n : ℕ) : ℕ :=
  (Module.length (SetLike.GradeZero.subring 𝒜) (hsamPiece 𝒜 ℳ n)).toNat

/-- The Hilbert series of a graded module, the power series with the coefficients `H_M(n)`. -/
noncomputable def hsamSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n => (hsamHilbert 𝒜 ℳ n : ℤ)

variable {r : ℕ} (x : Fin r → S) (hx : ∀ i, x i ∈ 𝒜 1)

/-- The multiplication by a homogeneous element of degree `1`, from `M_n` to `M_{n+1}`. -/
def hsamMul {s : S} (hs : s ∈ 𝒜 1) (n : ℕ) :
    hsamPiece 𝒜 ℳ n →ₗ[SetLike.GradeZero.subring 𝒜] hsamPiece 𝒜 ℳ (n + 1) where
  toFun m := ⟨s • (m : M), by
    have h := SetLike.GradedSMul.smul_mem (A := 𝒜) (B := ℳ) hs m.2
    rwa [vadd_eq_add, add_comm] at h⟩
  map_add' a b := Subtype.ext (smul_add _ _ _)
  map_smul' c a := Subtype.ext (smul_comm s (c : S) (a : M))

theorem hsam_family_noetherian [IsNoetherian S M]
    (hgen : Algebra.adjoin (SetLike.GradeZero.subring 𝒜) (Set.range x) = ⊤) :
    WellFoundedGT (HsamFamily fun i => hsamMul 𝒜 ℳ (hx i)) := by
  let g : HsamFamily (fun i => hsamMul 𝒜 ℳ (hx i)) → Submodule S M := fun N =>
    { carrier := {m | ∀ k, hsamComp ℳ k m ∈ (N.1 k).map (hsamPiece 𝒜 ℳ k).subtype}
      zero_mem' := fun k => by rw [map_zero]; exact zero_mem _
      add_mem' := fun {a b} ha hb k => by rw [map_add]; exact add_mem (ha k) (hb k)
      smul_mem' := fun s => by
        have hs : s ∈ Algebra.adjoin (SetLike.GradeZero.subring 𝒜) (Set.range x) := by
          rw [hgen]; trivial
        induction hs using Algebra.adjoin_induction with
        | mem s hs =>
          obtain ⟨i, rfl⟩ := hs
          intro m hm k
          rw [hsam_comp_smul 𝒜 ℳ (hx i)]
          split_ifs with hk
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
            rw [Nat.add_sub_cancel]
            obtain ⟨m', h, h'⟩ := hm k
            rw [← h']
            exact ⟨hsamMul 𝒜 ℳ (hx i) k m', N.2 i k ⟨m', h, rfl⟩, rfl⟩
          · exact zero_mem _
        | algebraMap c =>
          intro m hm k
          have h := hsam_comp_smul 𝒜 ℳ c.2 k m
          rw [ite_eq_left (Nat.zero_le k), Nat.sub_zero] at h
          rw [algebraMap_smul]
          change hsamComp ℳ k ((c : S) • m) ∈ _
          rw [h]
          exact Submodule.smul_mem _ c (hm k)
        | add a b _ _ ha hb =>
          intro m hm k
          rw [add_smul, map_add]
          exact add_mem (ha hm k) (hb hm k)
        | mul a b _ _ ha hb =>
          intro m hm
          rw [mul_smul]
          exact ha (hb hm) }
  have hmem : ∀ N n (m : hsamPiece 𝒜 ℳ n), (m : M) ∈ g N ↔ m ∈ N.1 n := by
    intro N n m
    constructor
    · intro h
      have h1 := h n
      rw [hsam_comp_same ℳ m.2] at h1
      obtain ⟨m', h, h'⟩ := h1
      rwa [← Subtype.ext h']
    · intro h k
      by_cases hk : n = k
      · subst hk
        rw [hsam_comp_same ℳ m.2]
        exact ⟨m, h, rfl⟩
      · rw [hsam_comp_ne ℳ m.2 hk]
        exact zero_mem _
  have hg : Monotone g := fun L L' h m hm k => Submodule.map_mono (h k) (hm k)
  have hi : Function.Injective g := fun L L' h => by
    refine Subtype.ext (funext fun n => ?_)
    ext m
    rw [← hmem, h, hmem]
  exact (hg.strictMono_of_injective hi).wellFoundedGT

theorem hsam_cancel {H : ℕ → ℕ} (r : ℕ) (N : ℤ[X])
    (hN : (1 - PowerSeries.X) ^ r * PowerSeries.mk (fun n => (H n : ℤ)) = (N : PowerSeries ℤ))
    (h : hilbertPoly (N.map (Int.castRingHom ℚ)) r ≠ 0) :
    ∃ (c : ℕ) (g : ℤ[X]), g.eval 1 ≠ 0 ∧
      (1 - PowerSeries.X) ^ c * PowerSeries.mk (fun n => (H n : ℤ)) = (g : PowerSeries ℤ) := by
  induction r generalizing N with
  | zero => exact absurd rfl h
  | succ r ih =>
    by_cases h0 : N.eval 1 = 0
    · obtain ⟨N', rfl⟩ := dvd_iff_isRoot.mpr h0
      have h1 : (1 - PowerSeries.X) ^ r * PowerSeries.mk (fun n => (H n : ℤ)) =
          ((-N' : ℤ[X]) : PowerSeries ℤ) := by
        have h2 : (1 - PowerSeries.X : PowerSeries ℤ) ≠ 0 := by
          intro h
          have := congrArg (PowerSeries.coeff 0) h
          simp at this
        refine mul_left_cancel₀ h2 ?_
        rw [← mul_assoc, ← pow_succ', hN]
        simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.C_1,
          Polynomial.coe_neg, Polynomial.coe_one]
        ring
      refine ih (-N') h1 ?_
      rwa [← hsam_eventually_unique (hsam_series_eventually hN) (hsam_series_eventually h1)]
    · exact ⟨r + 1, N, h0, hN⟩

/-- **Hilbert's theorem.** Let `S` be a graded ring with `S_0` Artinian, generated as an
`S_0`-algebra by `r` elements of `S_1`. Let `M` be a finitely generated graded `S`-module.

1. There is a polynomial `N ∈ ℤ[t]` with `HS_M(t) = N(t) / (1 - t)^r`.
2. There is a unique polynomial `P_M ∈ ℚ[n]` with `H_M(n) = P_M(n)` for all large `n`, and
   `deg P_M ≤ r - 1` if `P_M ≠ 0`.
3. If `P_M ≠ 0`, cancel the factors `1 - t` to write `HS_M(t) = g(t) / (1 - t)^c` with `g(1) ≠ 0`.
   Then `c ≥ 1`, `deg P_M = c - 1`, and the leading coefficient of `P_M` is `g(1) / (c - 1)!`.

In Lean: the equations between series have no denominators. The number `r - 1` is not negative in
part 2, and this is stated as `deg P_M < r`. Part 3 has the existence of `c` and `g` first, and then
the conclusion for each such pair. -/
@[book "thm:hsam-hilbert"]
theorem hsam_hilbert [IsArtinianRing (SetLike.GradeZero.subring 𝒜)] [Module.Finite S M]
    (hx : ∀ i, x i ∈ 𝒜 1)
    (hgen : Algebra.adjoin (SetLike.GradeZero.subring 𝒜) (Set.range x) = ⊤) :
    (∀ n, Module.length (SetLike.GradeZero.subring 𝒜) (hsamPiece 𝒜 ℳ n) ≠ ⊤) ∧
    (∃ N : ℤ[X], (1 - PowerSeries.X) ^ r * hsamSeries 𝒜 ℳ = (N : PowerSeries ℤ)) ∧
    ∃! P : ℚ[X], HsamEventually (fun n => hsamHilbert 𝒜 ℳ n) P ∧ (P ≠ 0 → P.natDegree < r) ∧
      (P ≠ 0 → (∃ (c : ℕ) (g : ℤ[X]), g.eval 1 ≠ 0 ∧
          (1 - PowerSeries.X) ^ c * hsamSeries 𝒜 ℳ = (g : PowerSeries ℤ)) ∧
        ∀ (c : ℕ) (g : ℤ[X]), g.eval 1 ≠ 0 →
          (1 - PowerSeries.X) ^ c * hsamSeries 𝒜 ℳ = (g : PowerSeries ℤ) →
          1 ≤ c ∧ P.natDegree = c - 1 ∧
            P.leadingCoeff = g.eval 1 / ((c - 1).factorial : ℚ)) := by
  have hfin : Algebra.FiniteType (SetLike.GradeZero.subring 𝒜) S :=
    ⟨⟨(Set.finite_range x).toFinset, by rw [Set.Finite.coe_toFinset, hgen]⟩⟩
  have hS : IsNoetherianRing S :=
    Algebra.FiniteType.isNoetherianRing (SetLike.GradeZero.subring 𝒜) S
  have hlen : ∀ n, Module.length (SetLike.GradeZero.subring 𝒜) (hsamPiece 𝒜 ℳ n) ≠ ⊤ := by
    intro n
    have := hsam_piece_noetherian 𝒜 ℳ n
    exact Module.length_ne_top
  obtain ⟨N, hN⟩ := hsam_family r (fun n => hsamPiece 𝒜 ℳ n) (fun i => hsamMul 𝒜 ℳ (hx i))
    (fun i j n m => Subtype.ext (smul_comm (x i) (x j) (m : M))) hlen
    (hsam_family_noetherian 𝒜 ℳ x hx hgen)
  have hev := hsam_series_eventually hN
  refine ⟨hlen, ⟨N, hN⟩, hilbertPoly (N.map (Int.castRingHom ℚ)) r, ⟨hev, fun h => ?_, fun h => ?_⟩,
    fun Q hQ => hsam_eventually_unique hQ.1 hev⟩
  · cases r with
    | zero => exact absurd rfl h
    | succ r => exact Nat.lt_succ_of_le (hsam_hilbertPoly_natDegree _ r)
  · have h3 : ∀ (c : ℕ) (g : ℤ[X]), g.eval 1 ≠ 0 →
        (1 - PowerSeries.X) ^ c * hsamSeries 𝒜 ℳ = (g : PowerSeries ℤ) →
        1 ≤ c ∧ (hilbertPoly (N.map (Int.castRingHom ℚ)) r).natDegree = c - 1 ∧
          (hilbertPoly (N.map (Int.castRingHom ℚ)) r).leadingCoeff =
            g.eval 1 / ((c - 1).factorial : ℚ) := by
      intro c g hg h1
      have h2 := hsam_eventually_unique hev (hsam_series_eventually h1)
      rw [h2] at h ⊢
      cases c with
      | zero => exact absurd rfl h
      | succ c =>
        have h4 := hsam_hilbertPoly_coeff (g.map (Int.castRingHom ℚ)) c
        have h5 : (g.map (Int.castRingHom ℚ)).eval 1 = (g.eval 1 : ℤ) := by
          rw [← map_one (Int.castRingHom ℚ), eval_map_apply]
          rfl
        rw [h5] at h4
        have h6 : (hilbertPoly (g.map (Int.castRingHom ℚ)) (c + 1)).natDegree = c := by
          refine natDegree_eq_of_le_of_coeff_ne_zero (hsam_hilbertPoly_natDegree _ c) ?_
          rw [h4]
          have : ((g.eval 1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hg
          positivity
        refine ⟨Nat.succ_le_succ (Nat.zero_le _), h6, ?_⟩
        rw [leadingCoeff, h6, h4]
        rfl
    refine ⟨?_, h3⟩
    exact hsam_cancel r N hN h

end Graded

/-! ### The associated graded ring -/

section AssociatedGraded

/-- Let `I` be an ideal of a ring `A`. The associated graded ring of `I` is the direct sum of the
quotients `I^n / I^{n+1}` for `n ≥ 0`, with `(a + I^{m+1}) (b + I^{n+1}) = ab + I^{m+n+1}` for
`a ∈ I^m` and `b ∈ I^n`. Here `I^0 = A`.

In Lean: the quotient of the Rees algebra `⊕ I^n t^n` by the ideal generated by `I`, which consists
of the polynomials with coefficients in `I^{n+1}` at `t^n`. -/
@[book "def:hsam-associated-graded"]
abbrev hsamGraded {A : Type u} [CommRing A] (I : Ideal A) : Type u :=
  acmpGraded I

/-- For an `A`-module `M`, the graded module of `I` is the direct sum of the quotients
`I^n M / I^{n+1} M`. It is a module over the associated graded ring of `I` by the same rule.

In Lean: the quotient of the module `⊕ I^n M t^n` over the Rees algebra by its product with the
ideal generated by `I`. -/
@[book "def:hsam-associated-graded"]
abbrev hsamGradedMod {A : Type u} [CommRing A] (I : Ideal A) (M : Type v) [AddCommGroup M]
    [Module A M] : Type v :=
  (I.stableFiltration (⊤ : Submodule A M)).submodule ⧸
    (I.map (algebraMap A (reesAlgebra I)) •
      (⊤ : Submodule (reesAlgebra I) (I.stableFiltration (⊤ : Submodule A M)).submodule))

variable {A : Type u} [CommRing A]

/-- The class of an element of `I` in the part `I / I^2` of the associated graded ring. -/
noncomputable def hsamClass (I : Ideal A) (a : I) : hsamGraded I :=
  Ideal.Quotient.mk _ ⟨monomial 1 (a : A), reesAlgebra.monomial_mem.mpr (by
    rw [pow_one]; exact a.2)⟩

theorem hsam_rees_finite [IsNoetherianRing A] (I : Ideal A) (M : Type v) [AddCommGroup M]
    [Module A M] [Module.Finite A M] :
    Module.Finite (reesAlgebra I) (I.stableFiltration (⊤ : Submodule A M)).submodule := by
  rw [Module.Finite.iff_fg, Ideal.Filtration.submodule_fg_iff_stable _
    (fun i => IsNoetherian.noetherian _)]
  exact Ideal.stableFiltration_stable I ⊤

/-- **Lemma (finiteness of the associated graded ring).** Let `A` be a Noetherian ring,
`I = (a_1, ..., a_r)` an ideal and `M` a finitely generated `A`-module. Then the classes of
`a_1, ..., a_r` in `I / I^2` generate the associated graded ring of `I` as an algebra over `A / I`.
So this ring is Noetherian and generated in degree `1`. The graded module of `M` is finitely
generated over it.

In Lean: the algebra structure is over `A`, and `A → gr_I(A)` has the image `A / I`. -/
@[book "lem:hsam-associated-graded"]
theorem hsam_associated_graded [IsNoetherianRing A] {r : ℕ} (I : Ideal A) (a : Fin r → I)
    (hI : I = Ideal.span (Set.range fun i => (a i : A))) (M : Type v) [AddCommGroup M]
    [Module A M] [Module.Finite A M] :
    Algebra.adjoin A (Set.range fun i => hsamClass I (a i)) = ⊤ ∧ IsNoetherianRing (hsamGraded I) ∧
      Module.Finite (hsamGraded I) (hsamGradedMod I M) := by
  have hf := hsam_rees_finite I M
  refine ⟨?_, inferInstance, Module.Finite.of_restrictScalars_finite (reesAlgebra I) _ _⟩
  let y : Fin r → reesAlgebra I := fun i =>
    ⟨monomial 1 (a i : A), reesAlgebra.monomial_mem.mpr (by rw [pow_one]; exact (a i).2)⟩
  have h1 : reesAlgebra I ≤ (Algebra.adjoin A (Set.range y)).map (reesAlgebra I).val := by
    conv_lhs => rw [← adjoin_monomial_eq_reesAlgebra]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨b, hb, rfl⟩
    have hb' : b ∈ Ideal.span (Set.range fun i => (a i : A)) := by rwa [← hI]
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hb'
    rw [map_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [← smul_eq_mul, map_smul]
    refine Subalgebra.smul_mem _ ?_ _
    exact Subalgebra.mem_map.mpr ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩, rfl⟩
  have h2 : Algebra.adjoin A (Set.range y) = ⊤ := by
    rw [eq_top_iff]
    rintro p -
    obtain ⟨q, hq, h⟩ := h1 p.2
    rwa [← Subtype.ext h]
  have h3 := congrArg (Subalgebra.map (Ideal.Quotient.mkₐ A
    (I.map (algebraMap A (reesAlgebra I))))) h2
  rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top] at h3
  exact h3.trans ((AlgHom.range_eq_top _).mpr (Ideal.Quotient.mkₐ_surjective A _))

end AssociatedGraded

/-! ### Samuel's theorem -/

section Samuel

variable {A : Type u} [CommRing A] {M : Type v} [AddCommGroup M] [Module A M]

theorem hsam_smul_mem {q : Ideal A} {a : A} (ha : a ∈ q) {n : ℕ} {m : M}
    (hm : m ∈ (q ^ n • ⊤ : Submodule A M)) : a • m ∈ (q ^ (n + 1) • ⊤ : Submodule A M) := by
  rw [pow_succ', Submodule.mul_smul]
  exact Submodule.smul_mem_smul ha hm

theorem hsam_pow_le (q : Ideal A) (n : ℕ) :
    (q ^ (n + 1) • ⊤ : Submodule A M) ≤ q ^ n • ⊤ :=
  Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ n))

variable (M) in
/-- The quotient `q^n M / q^{n+1} M`, as a submodule of `M / q^{n+1} M`. -/
def hsamQuot (q : Ideal A) (n : ℕ) : Submodule A (M ⧸ (q ^ (n + 1) • ⊤ : Submodule A M)) :=
  (q ^ n • ⊤ : Submodule A M).map (q ^ (n + 1) • ⊤ : Submodule A M).mkQ

theorem hsam_mkQ_mem_quot {q : Ideal A} {n : ℕ} {m : M} :
    (q ^ (n + 1) • ⊤ : Submodule A M).mkQ m ∈ hsamQuot M q n ↔
      m ∈ (q ^ n • ⊤ : Submodule A M) := by
  constructor
  · rintro ⟨m', hm', h⟩
    have h1 := (Submodule.Quotient.eq _).mp h
    have h2 := Submodule.sub_mem _ hm' (hsam_pow_le q n h1)
    rwa [sub_sub_cancel] at h2
  · exact fun h => ⟨m, h, rfl⟩

variable (M) in
/-- The multiplication by an element of `q`, from `q^n M / q^{n+1} M` to the next quotient. -/
def hsamQuotMul {q : Ideal A} {a : A} (ha : a ∈ q) (n : ℕ) :
    hsamQuot M q n →ₗ[A] hsamQuot M q (n + 1) :=
  (Submodule.mapQ _ _ (LinearMap.lsmul A M a) (fun _ hm => hsam_smul_mem ha hm)).restrict (by
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨a • m, hsam_smul_mem ha hm, rfl⟩)

theorem hsam_quotMul_coe {q : Ideal A} {a : A} (ha : a ∈ q) (n : ℕ) {m : M}
    (y : hsamQuot M q n) (h : (y : M ⧸ (q ^ (n + 1) • ⊤ : Submodule A M)) =
      (q ^ (n + 1) • ⊤ : Submodule A M).mkQ m) :
    (hsamQuotMul M ha n y : M ⧸ (q ^ (n + 1 + 1) • ⊤ : Submodule A M)) =
      (q ^ (n + 1 + 1) • ⊤ : Submodule A M).mkQ (a • m) := by
  rw [hsamQuotMul, LinearMap.coe_restrict_apply, h]
  rfl

theorem hsam_quot_smul {r : ℕ} {q : Ideal A} (x : Fin r → A) (hx : ∀ i, x i ∈ q)
    (N : HsamFamily fun i => hsamQuotMul M (hx i)) (n : ℕ) {a : A}
    (ha : a ∈ Ideal.span (Set.range x)) {m : M}
    (hm : (q ^ (n + 1) • ⊤ : Submodule A M).mkQ m ∈ (N.1 n).map (hsamQuot M q n).subtype) :
    (q ^ (n + 1 + 1) • ⊤ : Submodule A M).mkQ (a • m) ∈
      (N.1 (n + 1)).map (hsamQuot M q (n + 1)).subtype := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨y, hy, h⟩ := Submodule.mem_map.mp hm
    have h1 : hsamQuotMul M (hx i) n y ∈ N.1 (n + 1) := N.2 i n (Submodule.mem_map_of_mem hy)
    exact Submodule.mem_map.mpr ⟨_, h1, hsam_quotMul_coe (hx i) n y h⟩
  | zero =>
    rw [zero_smul, map_zero]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [add_smul, map_add]
    exact add_mem ha hb
  | smul c a _ ha =>
    rw [smul_assoc, map_smul]
    exact Submodule.smul_mem _ c ha

theorem hsam_quot_family [IsNoetherianRing A] [Module.Finite A M] {r : ℕ} {q : Ideal A}
    (x : Fin r → A) (hx : ∀ i, x i ∈ q) (hq : q = Ideal.span (Set.range x)) :
    WellFoundedGT (HsamFamily fun i => hsamQuotMul M (hx i)) := by
  let F : HsamFamily (fun i => hsamQuotMul M (hx i)) → q.Filtration M := fun N =>
    { N := fun n => ((N.1 n).map (hsamQuot M q n).subtype).comap
        (q ^ (n + 1) • ⊤ : Submodule A M).mkQ
      mono := fun n m hm => by
        obtain ⟨y, -, h⟩ := hm
        have h1 : m ∈ (q ^ (n + 1) • ⊤ : Submodule A M) := by
          rw [← hsam_mkQ_mem_quot, ← h]
          exact y.2
        have h2 : (q ^ (n + 1) • ⊤ : Submodule A M).mkQ m = 0 :=
          (Submodule.Quotient.mk_eq_zero _).mpr h1
        rw [Submodule.mem_comap, h2]
        exact zero_mem _
      smul_le := fun n => by
        refine Submodule.smul_le.mpr fun a ha m hm => ?_
        rw [hq] at ha
        exact hsam_quot_smul x hx N n ha hm }
  have hmem : ∀ N n (m : M) (hm : m ∈ (q ^ n • ⊤ : Submodule A M)), m ∈ (F N).N n ↔
      (⟨_, hsam_mkQ_mem_quot.mpr hm⟩ : hsamQuot M q n) ∈ N.1 n := by
    intro N n m hm
    constructor
    · rintro ⟨y, hy, h⟩
      rwa [← show y = (⟨_, hsam_mkQ_mem_quot.mpr hm⟩ : hsamQuot M q n) from Subtype.ext h]
    · exact fun h => ⟨_, h, rfl⟩
  let P := (q.stableFiltration (⊤ : Submodule A M)).submodule
  have hfin : Module.Finite (reesAlgebra q) P := hsam_rees_finite q M
  have hP : IsNoetherian (reesAlgebra q) P := inferInstance
  let g : HsamFamily (fun i => hsamQuotMul M (hx i)) → Submodule (reesAlgebra q) P := fun N =>
    (F N).submodule.comap P.subtype
  have hg : Monotone g := fun N N' h p hp i =>
    Submodule.comap_mono (Submodule.map_mono (h i)) (hp i)
  have hsing : ∀ n (m : M) (hm : m ∈ (q ^ n • ⊤ : Submodule A M)),
      ∃ p : P, ∀ N, p ∈ g N ↔ m ∈ (F N).N n := by
    intro n m hm
    have hs : ∀ G : q.Filtration M, PolynomialModule.single A n m ∈ G.submodule ↔ m ∈ G.N n := by
      intro G
      constructor
      · intro h
        have := h n
        rwa [PolynomialModule.coeff_single, Finsupp.single_eq_same] at this
      · intro h i
        rw [PolynomialModule.coeff_single, Finsupp.single_apply]
        split_ifs with hi
        · exact hi ▸ h
        · exact zero_mem _
    exact ⟨⟨PolynomialModule.single A n m, (hs _).mpr hm⟩, fun N => hs (F N)⟩
  have hi : Function.Injective g := fun N N' h => by
    refine Subtype.ext (funext fun n => ?_)
    ext ⟨y, hy⟩
    obtain ⟨m, hm, rfl⟩ := id hy
    obtain ⟨p, hp⟩ := hsing n m hm
    rw [← hmem N n m hm, ← hmem N' n m hm, ← hp, ← hp, h]
  exact (hg.strictMono_of_injective hi).wellFoundedGT

/-- An ideal of definition of the local ring `(A, m, k)` is an ideal `q` with `m^N ⊆ q ⊆ m` for some
`N ≥ 1`. -/
@[book "def:hsam-ideal-of-definition"]
def HsamIdealOfDefinition [IsLocalRing A] (q : Ideal A) : Prop :=
  q ≤ IsLocalRing.maximalIdeal A ∧ ∃ N ≥ 1, IsLocalRing.maximalIdeal A ^ N ≤ q

theorem hsam_maximal_def [IsLocalRing A] : HsamIdealOfDefinition (IsLocalRing.maximalIdeal A) :=
  ⟨le_rfl, 1, le_rfl, by rw [pow_one]⟩

theorem HsamIdealOfDefinition.pow [IsLocalRing A] {q : Ideal A} (hq : HsamIdealOfDefinition q)
    (n : ℕ) : HsamIdealOfDefinition (q ^ (n + 1)) := by
  obtain ⟨h1, N, hN, h2⟩ := hq
  refine ⟨(Ideal.pow_le_self (Nat.succ_ne_zero n)).trans h1, N * (n + 1),
    Nat.mul_pos hN (Nat.succ_pos n), ?_⟩
  rw [pow_mul]
  exact Ideal.pow_right_mono h2 _

theorem hsam_length_ne_top_aux [IsLocalRing A] [IsNoetherianRing A] [Module.Finite A M]
    {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    Module.length A (M ⧸ (q • ⊤ : Submodule A M)) ≠ ⊤ := by
  obtain ⟨h1, N, hN, h2⟩ := hq
  have hm : IsLocalRing.maximalIdeal A ∈ q.minimalPrimes :=
    ⟨⟨inferInstance, h1⟩, fun p hp _ => hp.1.le_of_pow_le (h2.trans hp.2)⟩
  have hart := IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing q hm
  have hfin : Module.Finite (A ⧸ q) (M ⧸ (q • ⊤ : Submodule A M)) :=
    Module.Finite.of_restrictScalars_finite A _ _
  rw [Module.length_eq_of_surjective (R := A ⧸ q) Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top

theorem hsam_length_ne_top [IsLocalRing A] [IsNoetherianRing A] [Module.Finite A M]
    {q : Ideal A} (hq : HsamIdealOfDefinition q) (n : ℕ) :
    Module.length A (M ⧸ (q ^ n • ⊤ : Submodule A M)) ≠ ⊤ := by
  cases n with
  | zero =>
    have : Subsingleton (M ⧸ (q ^ 0 • ⊤ : Submodule A M)) := by
      rw [Submodule.Quotient.subsingleton_iff, pow_zero, Submodule.one_smul]
    rw [Module.length_eq_zero]
    exact ENat.zero_ne_top
  | succ n => exact hsam_length_ne_top_aux (hq.pow n)

/-- In the situation of Samuel's theorem, the function `n ↦ ℓ(M / q^n M)` is the Hilbert-Samuel
function of `M` with respect to `q`. For `M = A` and `q = m` it is the function of `A`.

In Lean: the length is finite in Samuel's theorem. An infinite length has the value `0` here. -/
@[book "def:hsam-samuel-function"]
noncomputable def hsamLength (q : Ideal A) (M : Type v) [AddCommGroup M] [Module A M] (n : ℕ) :
    ℕ :=
  (Module.length A (M ⧸ (q ^ n • ⊤ : Submodule A M))).toNat

theorem hsam_length_zero (q : Ideal A) : hsamLength q M 0 = 0 := by
  have : Subsingleton (M ⧸ (q ^ 0 • ⊤ : Submodule A M)) := by
    rw [Submodule.Quotient.subsingleton_iff, pow_zero, Submodule.one_smul]
  rw [hsamLength, Module.length_eq_zero]
  rfl

theorem hsam_length_succ (q : Ideal A) (n : ℕ) :
    Module.length A (M ⧸ (q ^ (n + 1) • ⊤ : Submodule A M)) =
      Module.length A (hsamQuot M q n) + Module.length A (M ⧸ (q ^ n • ⊤ : Submodule A M)) := by
  refine Module.length_eq_add_of_exact (hsamQuot M q n).subtype
    (Submodule.mapQ _ _ LinearMap.id (hsam_pow_le q n)) (Submodule.subtype_injective _) ?_ ?_
  · intro y
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨(q ^ (n + 1) • ⊤ : Submodule A M).mkQ m, rfl⟩
  · intro y
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
    rw [Submodule.coe_subtype, Subtype.range_coe]
    exact (Submodule.Quotient.mk_eq_zero _).trans hsam_mkQ_mem_quot.symm

/-- **Samuel's theorem.** Let `(A, m, k)` be a Noetherian local ring, `q` an ideal of definition
generated by `r` elements, and `M` a finitely generated `A`-module. Then `ℓ(M / q^n M)` is finite
for every `n ≥ 0`. There is a unique polynomial `χ ∈ ℚ[n]` with `χ(n) = ℓ(M / q^n M)` for all large
`n`, and its degree is at most `r`. -/
@[book "thm:hsam-samuel"]
theorem hsam_samuel [IsLocalRing A] [IsNoetherianRing A] [Module.Finite A M] {q : Ideal A}
    (hq : HsamIdealOfDefinition q) {r : ℕ} (x : Fin r → A) (hx : q = Ideal.span (Set.range x)) :
    (∀ n, Module.length A (M ⧸ (q ^ n • ⊤ : Submodule A M)) ≠ ⊤) ∧
      ∃ χ : ℚ[X], (HsamEventually (fun n => hsamLength q M n) χ ∧ χ.degree ≤ r) ∧
        ∀ χ' : ℚ[X], HsamEventually (fun n => hsamLength q M n) χ' → χ' = χ := by
  have hfin := hsam_length_ne_top (M := M) hq
  have hxq : ∀ i, x i ∈ q := fun i => hx ▸ Ideal.subset_span ⟨i, rfl⟩
  have hG : ∀ n, Module.length A (hsamQuot M q n) ≠ ⊤ := fun n =>
    ne_top_of_le_ne_top (hfin (n + 1))
      (Module.length_le_of_injective _ (Submodule.subtype_injective _))
  obtain ⟨N, hN⟩ := hsam_family r (fun n => hsamQuot M q n) (fun i => hsamQuotMul M (hxq i))
    (fun i j n y => by
      obtain ⟨_, m, hm, rfl⟩ := y
      exact Subtype.ext (congrArg (q ^ (n + 1 + 1 + 1) • ⊤ : Submodule A M).mkQ
        (smul_comm (x i) (x j) m))) hG (hsam_quot_family x hxq hx)
  have key : (1 - PowerSeries.X) ^ (r + 1) * PowerSeries.mk (fun n => (hsamLength q M n : ℤ)) =
      ((X * N : ℤ[X]) : PowerSeries ℤ) := by
    rw [Polynomial.coe_mul, Polynomial.coe_X, ← hN, pow_succ, mul_assoc,
      mul_left_comm PowerSeries.X]
    congr 1
    ext n
    rw [sub_mul, one_mul, map_sub]
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_mk,
        hsam_length_zero]
      rfl
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, hsamLength, hsamLength, hsam_length_succ,
        ENat.toNat_add (hG n) (hfin n)]
      push_cast
      ring
  have hev := hsam_series_eventually key
  exact ⟨hfin, _, ⟨hev, degree_le_of_natDegree_le (hsam_hilbertPoly_natDegree _ r)⟩,
    fun χ' h => hsam_eventually_unique h hev⟩

open Classical in
/-- The Hilbert-Samuel polynomial `χ_{q, M}`, the polynomial of Samuel's theorem. For `M = A` and
`q = m` it is the polynomial of `A`.

In Lean: it is `0` if there is no such polynomial. -/
@[book "def:hsam-samuel-function"]
noncomputable def hsamPoly (q : Ideal A) (M : Type v) [AddCommGroup M] [Module A M] : ℚ[X] :=
  if h : ∃ χ : ℚ[X], HsamEventually (fun n => hsamLength q M n) χ then h.choose else 0

end Samuel

/-! ### The growth of a module -/

section Growth

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
variable {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M]
variable {L : Type w} [AddCommGroup L] [Module A L] [Module.Finite A L]

theorem hsam_poly_spec {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    HsamEventually (fun n => hsamLength q M n) (hsamPoly q M) := by
  have h : ∃ χ : ℚ[X], HsamEventually (fun n => hsamLength q M n) χ := by
    obtain ⟨r, x, hx⟩ :=
      Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian q)
    obtain ⟨-, χ, hχ, -⟩ := hsam_samuel (M := M) hq x hx.symm
    exact ⟨χ, hχ.1⟩
  unfold hsamPoly
  split_ifs
  exact h.choose_spec

theorem hsam_poly_large {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (hsamLength q M n : ℚ) = (hsamPoly q M).eval (n : ℚ) :=
  hsam_poly_spec hq

theorem hsam_poly_eq {q : Ideal A} (hq : HsamIdealOfDefinition q) {χ : ℚ[X]}
    (h : HsamEventually (fun n => hsamLength q M n) χ) : hsamPoly q M = χ :=
  hsam_eventually_unique (hsam_poly_spec hq) h

omit [IsNoetherianRing A] [Module.Finite A L] in
theorem hsam_length_le_of_surjective {q : Ideal A} [IsNoetherianRing A]
    (hq : HsamIdealOfDefinition q) (f : M →ₗ[A] L) (hf : Function.Surjective f) (n : ℕ) :
    hsamLength q L n ≤ hsamLength q M n := by
  refine ENat.toNat_le_toNat (Module.length_le_of_surjective
    (Submodule.mapQ _ _ f (Submodule.smul_top_le_comap_smul_top (q ^ n) f)) ?_)
    (hsam_length_ne_top hq n)
  intro y
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
  obtain ⟨m, rfl⟩ := hf y
  exact ⟨Submodule.mkQ _ m, rfl⟩

theorem hsam_length_congr {q : Ideal A} (hq : HsamIdealOfDefinition q) (e : M ≃ₗ[A] L) (n : ℕ) :
    hsamLength q L n = hsamLength q M n :=
  le_antisymm (hsam_length_le_of_surjective hq e.toLinearMap e.surjective n)
    (hsam_length_le_of_surjective hq e.symm.toLinearMap e.symm.surjective n)

theorem hsam_poly_congr {q : Ideal A} (hq : HsamIdealOfDefinition q) (e : M ≃ₗ[A] L) :
    hsamPoly q M = hsamPoly q L := by
  refine hsam_poly_eq hq ?_
  obtain ⟨n₀, h⟩ := hsam_poly_large (M := L) hq
  refine ⟨n₀, fun n hn => ?_⟩
  change (hsamLength q M n : ℚ) = _
  rw [← hsam_length_congr hq e n]
  exact h n hn

theorem hsam_length_le_of_le {p q : Ideal A} (hp : HsamIdealOfDefinition p) {n k : ℕ}
    (h : p ^ k ≤ q ^ n) : hsamLength q M n ≤ hsamLength p M k := by
  refine ENat.toNat_le_toNat (Module.length_le_of_surjective
    (Submodule.mapQ _ _ LinearMap.id (Submodule.smul_mono_left h)) ?_) (hsam_length_ne_top hp k)
  intro y
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
  exact ⟨Submodule.mkQ _ m, rfl⟩

theorem hsam_poly_nonneg {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 ≤ (hsamPoly q M).eval (n : ℚ) := by
  obtain ⟨n₀, h⟩ := hsam_poly_large (M := M) hq
  exact ⟨n₀, fun n hn => by rw [← h n hn]; positivity⟩

theorem hsam_poly_mono {p q : Ideal A} (hp : HsamIdealOfDefinition p)
    (hq : HsamIdealOfDefinition q) (h : ∀ n, hsamLength p M n ≤ hsamLength q L n) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 ≤ (hsamPoly p M).eval (n : ℚ) ∧
      (hsamPoly p M).eval (n : ℚ) ≤ (hsamPoly q L).eval (n : ℚ) := by
  obtain ⟨a, ha⟩ := hsam_poly_large (M := M) hp
  obtain ⟨b, hb⟩ := hsam_poly_large (M := L) hq
  refine ⟨max a b, fun n hn => ?_⟩
  rw [← ha n (le_of_max_le_left hn), ← hb n (le_of_max_le_right hn)]
  exact ⟨by positivity, by exact_mod_cast h n⟩

theorem hsam_degree_eq_maximal {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    (hsamPoly q M).degree = (hsamPoly (IsLocalRing.maximalIdeal A) M).degree := by
  have hm := hsam_maximal_def (A := A)
  apply le_antisymm
  · obtain ⟨N, hN, hle⟩ := hq.2
    let Q := (hsamPoly (IsLocalRing.maximalIdeal A) M).comp (C (N : ℚ) * X)
    have hQ : Q.degree ≤ (hsamPoly (IsLocalRing.maximalIdeal A) M).degree := by
      rcases eq_or_ne (hsamPoly (IsLocalRing.maximalIdeal A) M) 0 with h | h
      · have h0 : Q = 0 := by simp only [Q, h, zero_comp]
        rw [h0, h]
      · rw [degree_eq_natDegree h]
        refine degree_le_of_natDegree_le (natDegree_comp_le.trans ?_)
        exact (Nat.mul_le_mul_left _ ((natDegree_C_mul_le _ _).trans natDegree_X.le)).trans
          (mul_one _).le
    refine le_trans (hsam_degree_le ?_) hQ
    obtain ⟨a, ha⟩ := hsam_poly_large (M := M) hq
    obtain ⟨b, hb⟩ := hsam_poly_large (M := M) hm
    refine ⟨max a b, fun n hn => ?_⟩
    have hn2 : b ≤ N * n := (le_of_max_le_right hn).trans (Nat.le_mul_of_pos_left n hN)
    have h1 := hb (N * n) hn2
    have h2 : Q.eval (n : ℚ) = hsamLength (IsLocalRing.maximalIdeal A) M (N * n) := by
      rw [h1]
      simp [Q]
    rw [← ha n (le_of_max_le_left hn), h2]
    refine ⟨by positivity, ?_⟩
    exact_mod_cast hsam_length_le_of_le (M := M) (q := q) (n := n) (k := N * n) hm
      (by rw [pow_mul]; exact Ideal.pow_right_mono hle n)
  · exact hsam_degree_le (hsam_poly_mono hm hq fun n =>
      hsam_length_le_of_le hq (Ideal.pow_right_mono hq.1 n))

theorem hsam_length_pos [Nontrivial M] {q : Ideal A} (hq : HsamIdealOfDefinition q) (n : ℕ) :
    0 < hsamLength q M (n + 1) := by
  have h1 : Nontrivial (M ⧸ (q ^ (n + 1) • ⊤ : Submodule A M)) := by
    rw [Submodule.Quotient.nontrivial_iff]
    intro h
    have h2 := Submodule.eq_bot_of_le_smul_of_le_jacobson (q ^ (n + 1)) (⊤ : Submodule A M)
      Module.Finite.fg_top h.ge ((hq.pow n).1.trans (by
        rw [← Ideal.jacobson_bot]
        exact IsLocalRing.maximalIdeal_le_jacobson _))
    exact top_ne_bot h2
  exact ENat.toNat_pos (Module.length_pos (R := A)).ne' (hsam_length_ne_top hq (n + 1))

theorem hsam_poly_ne_zero [Nontrivial M] {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    hsamPoly q M ≠ 0 := by
  intro h
  obtain ⟨n₀, hn⟩ := hsam_poly_large (M := M) hq
  have h1 := hn (n₀ + 1) (Nat.le_succ _)
  rw [h, eval_zero] at h1
  have h2 := hsam_length_pos (M := M) hq n₀
  have h3 : hsamLength q M (n₀ + 1) = 0 := by exact_mod_cast h1
  omega

/-- **Proposition (the degree does not depend on the ideal).** Let `M` be a finitely generated
`A`-module. The degree of `χ_{q, M}` is the same for all ideals of definition `q` of `A`. If
`M ≠ 0`, it is at least `0`. -/
@[book "prop:hsam-independent"]
theorem hsam_independent :
    (∀ q q' : Ideal A, HsamIdealOfDefinition q → HsamIdealOfDefinition q' →
      (hsamPoly q M).degree = (hsamPoly q' M).degree) ∧
    (Nontrivial M → ∀ q : Ideal A, HsamIdealOfDefinition q → 0 ≤ (hsamPoly q M).degree) :=
  ⟨fun _ _ hq hq' => (hsam_degree_eq_maximal hq).trans (hsam_degree_eq_maximal hq').symm,
    fun _ _ hq => zero_le_degree_iff.mpr (hsam_poly_ne_zero hq)⟩

variable (A M) in
/-- The number `d(M)`, the degree of the Hilbert-Samuel polynomials of `M`. It is `-∞` for the zero
module. -/
noncomputable def hsamGrowth : WithBot ℕ :=
  (hsamPoly (IsLocalRing.maximalIdeal A) M).degree

variable (A) in
/-- The number `δ(A)`, the least number of generators of an ideal of definition. -/
noncomputable def hsamDelta : ℕ :=
  sInf {r | ∃ x : Fin r → A, HsamIdealOfDefinition (Ideal.span (Set.range x))}

variable (A) in
theorem hsam_delta_spec :
    ∃ x : Fin (hsamDelta A) → A, HsamIdealOfDefinition (Ideal.span (Set.range x)) := by
  refine Nat.sInf_mem (s := {r | ∃ x : Fin r → A,
    HsamIdealOfDefinition (Ideal.span (Set.range x))}) ?_
  obtain ⟨r, x, hx⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (IsLocalRing.maximalIdeal A))
  exact ⟨r, x, by rw [Ideal.span, hx]; exact hsam_maximal_def⟩

/-- **Proposition (growth is at most the number of equations).** For a Noetherian local ring `A`,
`d(A) ≤ δ(A)`. -/
@[book "prop:hsam-d-le-delta"]
theorem hsam_d_le_delta : hsamGrowth A A ≤ (hsamDelta A : WithBot ℕ) := by
  obtain ⟨x, hx⟩ := hsam_delta_spec A
  obtain ⟨-, χ, hχ, -⟩ := hsam_samuel (M := A) hx x rfl
  rw [hsamGrowth, ← hsam_degree_eq_maximal hx, hsam_poly_eq hx hχ.1]
  exact hχ.2

theorem hsam_growth_le_of_surjective (f : M →ₗ[A] L) (hf : Function.Surjective f) :
    hsamGrowth A L ≤ hsamGrowth A M :=
  hsam_degree_le (hsam_poly_mono hsam_maximal_def hsam_maximal_def
    (hsam_length_le_of_surjective hsam_maximal_def f hf))

/-! ### Exact sequences -/

omit [IsLocalRing A] [IsNoetherianRing A] [Module.Finite A M] in
theorem hsam_length_sub (P : Submodule A M) (q : Ideal A) (n : ℕ) :
    Module.length A (M ⧸ (q ^ n • ⊤ : Submodule A M)) =
      Module.length A (P ⧸ (q ^ n • ⊤ : Submodule A M).comap P.subtype) +
        Module.length A ((M ⧸ P) ⧸ (q ^ n • ⊤ : Submodule A (M ⧸ P))) := by
  refine Module.length_eq_add_of_exact
    (Submodule.mapQ _ _ P.subtype le_rfl)
    (Submodule.mapQ _ _ P.mkQ (Submodule.smul_top_le_comap_smul_top (q ^ n) P.mkQ)) ?_ ?_ ?_
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
    have h1 : (q ^ n • ⊤ : Submodule A M).mkQ m.1 = 0 := hy
    have h2 : m.1 ∈ (q ^ n • ⊤ : Submodule A M) := (Submodule.Quotient.mk_eq_zero _).mp h1
    exact (Submodule.Quotient.mk_eq_zero _).mpr h2
  · intro y
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨Submodule.mkQ _ m, rfl⟩
  · intro y
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
    constructor
    · intro h
      have h1 : P.mkQ m ∈ (q ^ n • ⊤ : Submodule A (M ⧸ P)) :=
        (Submodule.Quotient.mk_eq_zero _).mp h
      have h2 : (q ^ n • ⊤ : Submodule A (M ⧸ P)) = (q ^ n • ⊤ : Submodule A M).map P.mkQ := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
      rw [h2] at h1
      obtain ⟨m', hm', h3⟩ := h1
      have h4 : m - m' ∈ P := (Submodule.Quotient.eq P).mp h3.symm
      refine ⟨Submodule.mkQ _ ⟨m - m', h4⟩, ?_⟩
      refine (Submodule.Quotient.eq _).mpr ?_
      rw [Submodule.coe_subtype, sub_sub_cancel_left]
      exact Submodule.neg_mem _ hm'
    · rintro ⟨y, hy⟩
      obtain ⟨p, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [← hy]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      rw [show P.mkQ (P.subtype p) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr p.2]
      exact zero_mem _

theorem hsam_additive_sub (P : Submodule A M) [Nontrivial P] {q : Ideal A}
    (hq : HsamIdealOfDefinition q) :
    ∃ ρ : ℚ[X], hsamPoly q M = hsamPoly q (M ⧸ P) + hsamPoly q P - ρ ∧
      ρ.degree < hsamGrowth A P := by
  refine ⟨hsamPoly q (M ⧸ P) + hsamPoly q P - hsamPoly q M, by ring, ?_⟩
  obtain ⟨-, c, hc⟩ := acmp_artin_rees q P
  have hP0 : hsamPoly q P ≠ 0 := hsam_poly_ne_zero hq
  rw [hsamGrowth, ← hsam_degree_eq_maximal hq]
  refine lt_of_le_of_lt (hsam_degree_le ?_) (hsam_shift hP0 (c : ℚ))
  obtain ⟨a, ha⟩ := hsam_poly_large (M := M) hq
  obtain ⟨b, hb⟩ := hsam_poly_large (M := P) hq
  obtain ⟨d, hd⟩ := hsam_poly_large (M := M ⧸ P) hq
  refine ⟨a + (b + c) + d, fun n hn => ?_⟩
  have h1 := ha n (by omega)
  have h2 := hb n (by omega)
  have h3 := hd n (by omega)
  have h4 := hb (n - c) (by omega)
  have hcn : c ≤ n := by omega
  rw [Nat.cast_sub hcn] at h4
  have h5 : (q ^ n • ⊤ : Submodule A P) ≤ (q ^ n • ⊤ : Submodule A M).comap P.subtype :=
    Submodule.smul_top_le_comap_smul_top (q ^ n) P.subtype
  have h6 : (q ^ n • ⊤ : Submodule A M).comap P.subtype ≤ (q ^ (n - c) • ⊤ : Submodule A P) := by
    intro p hp
    have h7 := (hc n hcn).2.2 ⟨p.2, hp⟩
    have h8 : (q ^ (n - c) • ⊤ : Submodule A P).map P.subtype = q ^ (n - c) • P := by
      rw [Submodule.map_smul'', Submodule.map_subtype_top]
    rw [← h8] at h7
    obtain ⟨p', hp', h9⟩ := h7
    rwa [← Subtype.ext h9]
  have hsurj : ∀ (U V : Submodule A P) (h : U ≤ V),
      Function.Surjective (Submodule.mapQ U V LinearMap.id h) := by
    intro U V h y
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨Submodule.mkQ _ m, rfl⟩
  have hfin := hsam_length_ne_top (M := M) hq n
  have hfin' := hsam_length_ne_top (M := P) hq n
  have hle : Module.length A (P ⧸ (q ^ n • ⊤ : Submodule A M).comap P.subtype) ≤
      Module.length A (P ⧸ (q ^ n • ⊤ : Submodule A P)) :=
    Module.length_le_of_surjective _ (hsurj _ _ h5)
  have hsum := hsam_length_sub P q n
  have h10 : hsamLength q M n =
      (Module.length A (P ⧸ (q ^ n • ⊤ : Submodule A M).comap P.subtype)).toNat +
        hsamLength q (M ⧸ P) n := by
    rw [hsamLength, hsum, ENat.toNat_add (ne_top_of_le_ne_top hfin' hle)
      (hsam_length_ne_top hq n)]
    rfl
  have h11 := ENat.toNat_le_toNat hle hfin'
  have h12 := ENat.toNat_le_toNat (Module.length_le_of_surjective _ (hsurj _ _ h6))
    (ne_top_of_le_ne_top hfin' hle)
  have h11' : (Module.length A (P ⧸ (q ^ n • ⊤ : Submodule A M).comap P.subtype)).toNat ≤
    hsamLength q P n := h11
  have h12' : hsamLength q P (n - c) ≤
    (Module.length A (P ⧸ (q ^ n • ⊤ : Submodule A M).comap P.subtype)).toNat := h12
  simp only [eval_sub, eval_add, eval_comp, eval_X, eval_C]
  rw [← h1, ← h2, ← h3, ← h4]
  have h10' := congrArg (Nat.cast (R := ℚ)) h10
  push_cast at h10'
  have h11'' := (Nat.cast_le (α := ℚ)).mpr h11'
  have h12'' := (Nat.cast_le (α := ℚ)).mpr h12'
  constructor <;> linarith

/-- **Lemma (the leading terms add up).** Let `0 → N → M → L → 0` be an exact sequence of finitely
generated `A`-modules with `N ≠ 0`, and let `q` be an ideal of definition of `A`. Then
`χ_{q, M} = χ_{q, L} + χ_{q, N} - ρ`, where `ρ` is a polynomial with `deg ρ < d(N)`. In particular
`d(M) = max(d(N), d(L))`. -/
@[book "lem:hsam-additive"]
theorem hsam_additive {N : Type*} [AddCommGroup N] [Module A N] [Module.Finite A N] [Nontrivial N]
    (f : N →ₗ[A] M) (g : M →ₗ[A] L) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    (∃ ρ : ℚ[X], hsamPoly q M = hsamPoly q L + hsamPoly q N - ρ ∧ ρ.degree < hsamGrowth A N) ∧
      hsamGrowth A M = max (hsamGrowth A N) (hsamGrowth A L) := by
  have key : ∀ {q : Ideal A}, HsamIdealOfDefinition q →
      ∃ ρ : ℚ[X], hsamPoly q M = hsamPoly q L + hsamPoly q N - ρ ∧
        ρ.degree < hsamGrowth A N := by
    intro q hq
    let e : N ≃ₗ[A] LinearMap.range f := LinearEquiv.ofInjective f hf
    have : Nontrivial (LinearMap.range f) := e.symm.toEquiv.nontrivial
    let e' : (M ⧸ LinearMap.range f) ≃ₗ[A] L :=
      (Submodule.quotEquivOfEq _ _ hfg.linearMap_ker_eq.symm).trans
        (g.quotKerEquivOfSurjective hg)
    obtain ⟨ρ, h1, h2⟩ := hsam_additive_sub (LinearMap.range f) hq
    refine ⟨ρ, ?_, ?_⟩
    · rw [h1, hsam_poly_congr hq e', hsam_poly_congr hq e]
    · rwa [hsamGrowth, hsam_poly_congr hsam_maximal_def e]
  refine ⟨key hq, ?_⟩
  obtain ⟨ρ, h1, h2⟩ := key (hsam_maximal_def (A := A))
  have hN0 : hsamPoly (IsLocalRing.maximalIdeal A) N ≠ 0 := hsam_poly_ne_zero hsam_maximal_def
  have h3 : (hsamPoly (IsLocalRing.maximalIdeal A) N - ρ).degree =
      (hsamPoly (IsLocalRing.maximalIdeal A) N).degree := degree_sub_eq_left_of_degree_lt h2
  have h4 : (hsamPoly (IsLocalRing.maximalIdeal A) N - ρ).leadingCoeff =
      (hsamPoly (IsLocalRing.maximalIdeal A) N).leadingCoeff :=
    leadingCoeff_sub_of_degree_lt h2
  have h5 := hsam_leadingCoeff_nonneg (hsam_poly_nonneg (M := N) (hsam_maximal_def (A := A)))
  have h6 := hsam_leadingCoeff_nonneg (hsam_poly_nonneg (M := L) (hsam_maximal_def (A := A)))
  have h7 : (hsamPoly (IsLocalRing.maximalIdeal A) N).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr hN0
  rw [hsamGrowth, h1, add_sub_assoc, degree_add_eq_of_leadingCoeff_add_ne_zero, h3, max_comm]
  · rfl
  · rw [h4]
    have := lt_of_le_of_ne h5 h7.symm
    linarith

theorem hsam_add_one_le {a b : WithBot ℕ} (h : a < b) : a + 1 ≤ b := by
  induction a using WithBot.recBotCoe with
  | bot => rw [WithBot.bot_add]; exact bot_le
  | coe a =>
    induction b using WithBot.recBotCoe with
    | bot => exact absurd h not_lt_bot
    | coe b => exact WithBot.coe_le_coe.mpr (Nat.succ_le_of_lt (WithBot.coe_lt_coe.mp h))

/-- **Corollary (dividing by a nonzerodivisor).** Let `M ≠ 0` be a finitely generated `A`-module,
and let `x ∈ m` be such that `x u = 0` with `u ∈ M` implies `u = 0`. Then
`d(M / x M) ≤ d(M) - 1`.

In Lean: the inequality is `d(M / x M) + 1 ≤ d(M)`, with `-∞ + 1 = -∞`. It holds for each `x` in
`A` with the property. If `x` is a unit, then `M / x M = 0`. -/
@[book "cor:hsam-drop"]
theorem hsam_drop [Nontrivial M] (x : A) (hx : ∀ u : M, x • u = 0 → u = 0) :
    hsamGrowth A (M ⧸ (Ideal.span {x} • ⊤ : Submodule A M)) + 1 ≤ hsamGrowth A M := by
  have hinj : Function.Injective (LinearMap.lsmul A M x) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    exact fun u hu => hx u hu
  have hex : Function.Exact (LinearMap.lsmul A M x)
      (Ideal.span {x} • ⊤ : Submodule A M).mkQ := by
    intro m
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    simp
  obtain ⟨⟨ρ, h1, h2⟩, -⟩ := hsam_additive (LinearMap.lsmul A M x)
    (Ideal.span {x} • ⊤ : Submodule A M).mkQ hinj (Submodule.mkQ_surjective _) hex
    (hsam_maximal_def (A := A))
  have h3 : hsamPoly (IsLocalRing.maximalIdeal A)
      (M ⧸ (Ideal.span {x} • ⊤ : Submodule A M)) = ρ := by
    linear_combination -h1
  rw [← h3] at h2
  exact hsam_add_one_le h2

end Growth

/-! ### The dimension theorem -/

section Dimension

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

theorem hsam_chain (k : ℕ) : ∀ (I : Ideal A) (l : LTSeries (PrimeSpectrum A)), l.length = k →
    I ≤ l.head.asIdeal → (k : WithBot ℕ) ≤ hsamGrowth A (A ⧸ I) := by
  induction k with
  | zero =>
    intro I l _ hI
    have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr fun h =>
      l.head.isPrime.ne_top (top_le_iff.mp (h ▸ hI))
    exact (hsam_independent (A := A) (M := A ⧸ I)).2 this _ hsam_maximal_def
  | succ k ih =>
    intro I l hl hI
    have h0 : l.length ≠ 0 := by omega
    let p : Ideal A := l.head.asIdeal
    have hlt : l.head < (l.tail h0).head := by
      rw [RelSeries.head_tail]
      exact l.strictMono (by
        rw [Fin.lt_def]
        have : l.length + 1 ≠ 1 := by omega
        simp [Nat.mod_eq_of_lt (by omega : 1 < l.length + 1)])
    obtain ⟨x, hx1, hx0⟩ := IsConcreteLE.exists_of_lt (show p < (l.tail h0).head.asIdeal from hlt)
    have hp : p.IsPrime := l.head.isPrime
    have h1 := ih (p ⊔ Ideal.span {x}) (l.tail h0) (by rw [RelSeries.tail_length]; omega)
      (sup_le hlt.le ((Ideal.span_singleton_le_iff_mem _).mpr hx1))
    have : Nontrivial (A ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr hp.ne_top
    have h2 := hsam_drop (A := A) (M := A ⧸ p) x (by
      intro u hu
      obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
      have h3 : Ideal.Quotient.mk p (x * u) = 0 := hu
      rw [Ideal.Quotient.eq_zero_iff_mem] at h3 ⊢
      exact (hp.mem_or_mem h3).resolve_left hx0)
    let f : (A ⧸ p) →ₗ[A] A ⧸ (p ⊔ Ideal.span {x}) :=
      Submodule.mapQ p (p ⊔ Ideal.span {x}) LinearMap.id le_sup_left
    have hf : (Ideal.span {x} • ⊤ : Submodule A (A ⧸ p)) ≤ LinearMap.ker f := by
      refine Submodule.smul_le.mpr fun a ha y _ => ?_
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      exact Ideal.mul_mem_right y _ (Ideal.mem_sup_right ha)
    have h4 := hsam_growth_le_of_surjective (Submodule.liftQ _ f hf) (by
      intro y
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
      exact ⟨Submodule.mkQ _ (Submodule.mkQ _ y), rfl⟩)
    have h5 := hsam_growth_le_of_surjective
      (Submodule.mapQ I p LinearMap.id hI : (A ⧸ I) →ₗ[A] A ⧸ p) (by
        intro y
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
        exact ⟨Submodule.mkQ _ y, rfl⟩)
    refine le_trans ?_ (h2.trans h5)
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (h1.trans h4) 1

/-- The number `d(M)` as an extended number, for the comparison with a dimension. -/
noncomputable def hsamGrowth' (A : Type u) [CommRing A] [IsLocalRing A] (M : Type v)
    [AddCommGroup M] [Module A M] : WithBot ℕ∞ :=
  (hsamGrowth A M).map (Nat.cast : ℕ → ℕ∞)

theorem hsam_growth_le_iff {a b : WithBot ℕ} :
    a.map (Nat.cast : ℕ → ℕ∞) ≤ b.map (Nat.cast : ℕ → ℕ∞) ↔ a ≤ b :=
  WithBot.map_le_iff _ Nat.cast_le

theorem hsam_quotient_dim_le (I : Ideal A) : prspDim (A ⧸ I) ≤ hsamGrowth' A (A ⧸ I) := by
  refine iSup_le fun l => ?_
  let f : PrimeSpectrum (A ⧸ I) → PrimeSpectrum A :=
    PrimeSpectrum.comap (Ideal.Quotient.mk I)
  have hf : StrictMono f := by
    refine Monotone.strictMono_of_injective (fun p p' h => Ideal.comap_mono h) ?_
    exact PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
  have h := hsam_chain l.length I (l.map f hf) rfl (by
    intro a ha
    change Ideal.Quotient.mk I a ∈ l.head.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
    exact zero_mem _)
  exact hsam_growth_le_iff.mpr h

theorem hsam_growth_bot_quotient : hsamGrowth A (A ⧸ (⊥ : Ideal A)) = hsamGrowth A A := by
  rw [hsamGrowth, hsamGrowth, hsam_poly_congr hsam_maximal_def
    ((⊥ : Submodule A A).quotEquivOfEqBot rfl)]

/-- **Proposition (the dimension is at most the growth).** For a Noetherian local ring `A`,
`dim A ≤ d(A)`. In particular `dim A` is finite. -/
@[book "prop:hsam-dim-le-d"]
theorem hsam_dim_le_d : prspDim A ≤ hsamGrowth' A A ∧ ∃ d : ℕ, prspDim A = d := by
  have h : prspDim A ≤ hsamGrowth' A A := by
    have h1 := hsam_quotient_dim_le (⊥ : Ideal A)
    rw [hsamGrowth', hsam_growth_bot_quotient] at h1
    exact (ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot A)).symm.le.trans h1
  refine ⟨h, ?_⟩
  have h2 : hsamGrowth A A ≤ _ := hsam_d_le_delta
  have h3 := h.trans (hsam_growth_le_iff.mpr h2)
  have h4 : prspDim A ≠ ⊥ := ringKrullDim_ne_bot
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp h4
  rw [← ha] at h3 ⊢
  have h5 : a ≤ (hsamDelta A : ℕ∞) := WithBot.coe_le_coe.mp h3
  obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h5)
  exact ⟨d, rfl⟩

omit [IsNoetherianRing A] in
theorem hsam_delta_le {d : ℕ} (x : Fin d → A)
    (hx : HsamIdealOfDefinition (Ideal.span (Set.range x))) : hsamDelta A ≤ d :=
  Nat.sInf_le ⟨x, hx⟩

theorem hsam_def_of_radical {q : Ideal A} (h : q.radical = IsLocalRing.maximalIdeal A) :
    HsamIdealOfDefinition q := by
  obtain ⟨n, hn⟩ := q.exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  rw [h] at hn
  exact ⟨h ▸ Ideal.le_radical, n + 1, Nat.succ_pos n,
    (Ideal.pow_le_pow_right (Nat.le_succ n)).trans hn⟩

/-- **Dimension theorem for local rings.** Let `(A, m, k)` be a Noetherian local ring. Then
`dim A = d(A) = δ(A)`. -/
@[book "thm:hsam-dimension"]
theorem hsam_dimension : prspDim A = hsamGrowth' A A ∧ hsamGrowth' A A = (hsamDelta A : ℕ) := by
  obtain ⟨h1, d, hd⟩ := hsam_dim_le_d (A := A)
  have h2 : hsamGrowth' A A ≤ (hsamDelta A : ℕ) := hsam_growth_le_iff.mpr hsam_d_le_delta
  obtain ⟨x, -, hx⟩ := (kpit_converse (A := A)).2 d hd
  have h3 : hsamDelta A ≤ d := hsam_delta_le x (hsam_def_of_radical hx)
  have h4 : ((hsamDelta A : ℕ) : WithBot ℕ∞) ≤ prspDim A := by
    rw [hd]
    exact_mod_cast h3
  exact ⟨le_antisymm h1 (h2.trans h4), le_antisymm h2 (h4.trans h1)⟩

end Dimension

section Change

variable {A : Type u} [CommRing A]

theorem hsam_length_ring_change {B : Type w} [CommRing B] [Algebra A B]
    (h : Function.Surjective (algebraMap A B)) {N : Type v} [AddCommGroup N] [Module A N]
    [Module B N] [IsScalarTower A B N] (q : Ideal A) (n : ℕ) :
    hsamLength (q.map (algebraMap A B)) N n = hsamLength q N n := by
  have h1 : ((q.map (algebraMap A B)) ^ n • ⊤ : Submodule B N).restrictScalars A =
      (q ^ n • ⊤ : Submodule A N) := by
    rw [← Ideal.map_pow, Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
  unfold hsamLength
  rw [← Module.length_eq_of_surjective (S := A) h]
  exact congrArg ENat.toNat ((Submodule.quotEquivOfEq _ _ h1.symm).trans
    (Submodule.Quotient.restrictScalarsEquiv A _)).length_eq.symm

theorem hsam_poly_of_length {B : Type w} [CommRing B] {M : Type v} [AddCommGroup M] [Module A M]
    {M' : Type*} [AddCommGroup M'] [Module B M'] {q : Ideal A} {q' : Ideal B}
    (h : ∀ n, hsamLength q M n = hsamLength q' M' n) : hsamPoly q M = hsamPoly q' M' := by
  have h1 : hsamLength q M = hsamLength q' M' := funext h
  unfold hsamPoly
  rw [h1]

end Change

section Module

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
variable {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M]

theorem hsam_quotient_growth {I : Ideal A} (hI : I ≠ ⊤) :
    hsamGrowth' A (A ⧸ I) = prspDim (A ⧸ I) := by
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : IsLocalRing (A ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hm : (IsLocalRing.maximalIdeal A).map (algebraMap A (A ⧸ I)) =
      IsLocalRing.maximalIdeal (A ⧸ I) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  rw [(hsam_dimension (A := A ⧸ I)).1, hsamGrowth', hsamGrowth', hsamGrowth, hsamGrowth, ← hm,
    hsam_poly_of_length (hsam_length_ring_change (A := A) (B := A ⧸ I) (N := A ⧸ I)
      Ideal.Quotient.mk_surjective (IsLocalRing.maximalIdeal A))]

theorem hsam_poly_of_subsingleton [Subsingleton M] {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    hsamPoly q M = 0 := by
  refine hsam_poly_eq hq ⟨0, fun n _ => ?_⟩
  have h : hsamLength q M n = 0 :=
    congrArg ENat.toNat (Module.length_eq_zero (R := A) (M := M ⧸ (q ^ n • ⊤ : Submodule A M)))
  change (hsamLength q M n : ℚ) = _
  rw [h, eval_zero, Nat.cast_zero]

theorem hsam_growth_of_subsingleton [Subsingleton M] : hsamGrowth A M = ⊥ := by
  rw [hsamGrowth, hsam_poly_of_subsingleton hsam_maximal_def, degree_zero]

theorem hsam_growth_pi (s : ℕ) : hsamGrowth A (Fin s → M) ≤ hsamGrowth A M := by
  rcases subsingleton_or_nontrivial M with h | h
  · rw [hsam_growth_of_subsingleton]
    exact bot_le
  induction s with
  | zero =>
    rw [hsam_growth_of_subsingleton]
    exact bot_le
  | succ s ih =>
    have h1 := (hsam_additive (M := Fin (s + 1) → M) (L := Fin s → M)
      (LinearMap.single A (fun _ : Fin (s + 1) => M) 0) (LinearMap.funLeft A M Fin.succ)
      (fun a b h => by simpa using congrFun h 0) (fun y => ⟨Fin.cons 0 y, rfl⟩) (by
        intro y
        constructor
        · intro hy
          refine ⟨y 0, funext (Fin.cases ?_ fun i => ?_)⟩
          · simp
          · have h2 : y i.succ = 0 := congrFun hy i
            simp [h2]
        · rintro ⟨m, rfl⟩
          funext i
          simp [LinearMap.funLeft_apply])
      (hsam_maximal_def (A := A))).2
    rw [h1]
    exact max_le le_rfl ih

theorem hsam_growth_le_of_injective {N : Type w} [AddCommGroup N] [Module A N] [Module.Finite A N]
    [Nontrivial N] (f : N →ₗ[A] M) (hf : Function.Injective f) :
    hsamGrowth A N ≤ hsamGrowth A M := by
  rw [(hsam_additive f (LinearMap.range f).mkQ hf (Submodule.mkQ_surjective _)
    (LinearMap.exact_map_mkQ_range f) (hsam_maximal_def (A := A))).2]
  exact le_max_left _ _

/-- **Corollary (growth of a module).** Let `M ≠ 0` be a finitely generated `A`-module with
annihilator `I`. Then `d(M) = dim A / I`. -/
@[book "cor:hsam-module-dimension"]
theorem hsam_module_dimension [Nontrivial M] :
    hsamGrowth' A M = prspDim (A ⧸ Module.annihilator A M) := by
  have hI : Module.annihilator A M ≠ ⊤ := by
    intro h
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    have h1 : (1 : A) ∈ Module.annihilator A M := h ▸ Submodule.mem_top
    exact hm (by rw [← one_smul A m]; exact Module.mem_annihilator.mp h1 m)
  have : Nontrivial (A ⧸ Module.annihilator A M) := Ideal.Quotient.nontrivial_iff.mpr hI
  rw [← hsam_quotient_growth hI]
  obtain ⟨s, x, hx⟩ :=
    Submodule.fg_iff_exists_fin_generating_family.mp (Module.Finite.fg_top (R := A) (M := M))
  have hgen : ∀ m : M, ∃ c : Fin s → A, ∑ i, c i • x i = m := fun m =>
    (Submodule.mem_span_range_iff_exists_fun A).mp (hx ▸ Submodule.mem_top)
  refine congrArg (WithBot.map _) (le_antisymm ?_ ?_)
  · let f : (Fin s → A ⧸ Module.annihilator A M) →ₗ[A] M :=
      ∑ i, (Submodule.liftQ (Module.annihilator A M) (LinearMap.toSpanSingleton A M (x i))
        (fun a ha => Module.mem_annihilator.mp ha (x i))) ∘ₗ LinearMap.proj i
    refine (hsam_growth_le_of_surjective f fun m => ?_).trans (hsam_growth_pi s)
    obtain ⟨c, hc⟩ := hgen m
    refine ⟨fun i => Submodule.mkQ _ (c i), ?_⟩
    rw [LinearMap.sum_apply]
    exact hc
  · let g : (A ⧸ Module.annihilator A M) →ₗ[A] (Fin s → M) :=
      Submodule.liftQ (Module.annihilator A M)
        (LinearMap.pi fun i => LinearMap.toSpanSingleton A M (x i))
        (fun a ha => funext fun i => Module.mem_annihilator.mp ha (x i))
    refine (hsam_growth_le_of_injective g ?_).trans (hsam_growth_pi s)
    refine LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ fun a ha => ?_)
    refine Module.mem_annihilator.mpr fun m => ?_
    obtain ⟨c, rfl⟩ := hgen m
    rw [Finset.smul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : a • x i = 0 := congrFun ha i
    rw [smul_comm, h1, smul_zero]

end Module

section Completion

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- **Corollary (completion keeps the dimension).** Let `Â` be the `m`-adic completion of the
Noetherian local ring `A`. Then `dim Â = dim A`, and `A` and `Â` have the same Hilbert-Samuel
function.

In Lean: `Â` is Mathlib's `AdicCompletion m A`, a local ring by `acmp_local`. -/
@[book "cor:hsam-completion"]
theorem hsam_completion :
    ∃ _ : IsLocalRing (AdicCompletion (IsLocalRing.maximalIdeal A) A),
      prspDim (AdicCompletion (IsLocalRing.maximalIdeal A) A) = prspDim A ∧
        ∀ n, hsamLength (IsLocalRing.maximalIdeal (AdicCompletion (IsLocalRing.maximalIdeal A) A))
          (AdicCompletion (IsLocalRing.maximalIdeal A) A) n =
            hsamLength (IsLocalRing.maximalIdeal A) A n := by
  obtain ⟨hl, -, h⟩ := acmp_local (IsLocalRing.maximalIdeal A)
  have hfg : (IsLocalRing.maximalIdeal A).FG := IsNoetherian.noetherian _
  have hm := (h hfg).1
  have hN := acmp_noetherian A (IsLocalRing.maximalIdeal A)
  have hlen : ∀ n, hsamLength
      (IsLocalRing.maximalIdeal (AdicCompletion (IsLocalRing.maximalIdeal A) A))
      (AdicCompletion (IsLocalRing.maximalIdeal A) A) n =
        hsamLength (IsLocalRing.maximalIdeal A) A n := by
    intro n
    obtain ⟨hker, hiso, -⟩ := acmp_complete (IsLocalRing.maximalIdeal A) hfg A
    obtain ⟨e⟩ := hiso n
    rw [hm]
    generalize IsLocalRing.maximalIdeal A = m at *
    let J : Ideal (AdicCompletion m A) := (m.map (algebraMap A (AdicCompletion m A))) ^ n
    have hJ : (J • ⊤ : Submodule (AdicCompletion m A) (AdicCompletion m A)) = J := by
      rw [smul_eq_mul, Ideal.mul_top]
    have hJ' : J.restrictScalars A = (m ^ n • ⊤ : Submodule A (AdicCompletion m A)) := by
      rw [Ideal.smul_top_eq_map, Ideal.map_pow]
    have hsurj : Function.Surjective (algebraMap A (AdicCompletion m A ⧸ J)) := by
      intro y
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval m A n y)
      refine ⟨a, ?_⟩
      refine (Ideal.Quotient.eq (I := J)).mpr ?_
      have h1 : algebraMap A (AdicCompletion m A) a - y ∈
          LinearMap.ker (AdicCompletion.eval m A n) := by
        rw [LinearMap.mem_ker, map_sub, ← ha]
        exact sub_self _
      rw [hker n, ← hJ'] at h1
      exact h1
    unfold hsamLength
    refine congrArg ENat.toNat ?_
    change Module.length (AdicCompletion m A) (AdicCompletion m A ⧸
      (J • ⊤ : Submodule (AdicCompletion m A) (AdicCompletion m A))) = _
    rw [(Submodule.quotEquivOfEq _ _ hJ).length_eq,
      Module.length_eq_of_surjective (S := AdicCompletion m A) (R := AdicCompletion m A ⧸ J)
        Ideal.Quotient.mk_surjective, ← Module.length_eq_of_surjective (S := A) hsurj,
      ← e.length_eq]
    exact (((Submodule.quotEquivOfEq _ _ hJ'.symm).trans
      (Submodule.Quotient.restrictScalarsEquiv A J)).length_eq).symm
  refine ⟨hl, ?_, hlen⟩
  rw [(hsam_dimension (A := AdicCompletion (IsLocalRing.maximalIdeal A) A)).1,
    (hsam_dimension (A := A)).1, hsamGrowth', hsamGrowth', hsamGrowth, hsamGrowth,
    hsam_poly_of_length hlen]

end Completion

section Parameters

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- **Proposition (dividing by one element).** Let `(A, m, k)` be a Noetherian local ring and
`f ∈ m`.

1. `dim A - 1 ≤ dim A / (f) ≤ dim A`.
2. `dim A / (f) = dim A - 1` if and only if `f` lies in no prime `p` with `dim A / p = dim A`.
3. If `f` is a nonzerodivisor, then `dim A / (f) = dim A - 1`.

In Lean: the difference is written as a sum, `dim A / (f) + 1 = dim A`. -/
@[book "prop:hsam-hypersurface"]
theorem hsam_hypersurface (f : A) (hf : f ∈ IsLocalRing.maximalIdeal A) :
    (prspDim A ≤ prspDim (A ⧸ Ideal.span {f}) + 1 ∧
        prspDim (A ⧸ Ideal.span {f}) ≤ prspDim A) ∧
      (prspDim (A ⧸ Ideal.span {f}) + 1 = prspDim A ↔
        ∀ p : PrimeSpectrum A, prspDim (A ⧸ p.asIdeal) = prspDim A → f ∉ p.asIdeal) ∧
      (f ∈ nonZeroDivisors A → prspDim (A ⧸ Ideal.span {f}) + 1 = prspDim A) := by
  have h1 : prspDim A ≤ prspDim (A ⧸ Ideal.span {f}) + 1 := by
    have h := ringKrullDim_le_ringKrullDim_quotient_add_encard ({f} : Set A)
      (Set.singleton_subset_iff.mpr (by
        rw [SetLike.mem_coe, ← Ideal.jacobson_bot]
        exact IsLocalRing.maximalIdeal_le_jacobson _ hf))
    rw [Set.encard_singleton] at h
    exact h
  have h2 : prspDim (A ⧸ Ideal.span {f}) ≤ prspDim A := ringKrullDim_quotient_le _
  have hI : Ideal.span {f} ≠ ⊤ := fun h =>
    Ideal.IsPrime.ne_top (I := IsLocalRing.maximalIdeal A) inferInstance
      (top_le_iff.mp (h ▸ (Ideal.span_singleton_le_iff_mem _).mpr hf))
  have : Nontrivial (A ⧸ Ideal.span {f}) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : IsLocalRing (A ⧸ Ideal.span {f}) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  refine ⟨⟨h1, h2⟩, ?_, fun h => le_antisymm (ringKrullDim_quotient_succ_le_of_nonZeroDivisor h) h1⟩
  obtain ⟨d, hd⟩ := (hsam_dim_le_d (A := A)).2
  obtain ⟨e, he⟩ := (hsam_dim_le_d (A := A ⧸ Ideal.span {f})).2
  constructor
  · intro h p hp hfp
    have h3 : prspDim (A ⧸ p.asIdeal) ≤ prspDim (A ⧸ Ideal.span {f}) :=
      ringKrullDim_le_of_surjective
        (Ideal.Quotient.factor ((Ideal.span_singleton_le_iff_mem _).mpr hfp))
        (Ideal.Quotient.factor_surjective _)
    rw [hp, ← h, he] at h3
    have h4 : e + 1 ≤ e := by exact_mod_cast h3
    omega
  · intro h
    by_contra hne
    rw [hd, he] at h1 h2 hne
    have h3 : d ≤ e + 1 := by exact_mod_cast h1
    have h4 : e ≤ d := by exact_mod_cast h2
    have h5 : e + 1 ≠ d := fun h => hne (by exact_mod_cast h)
    obtain rfl : e = d := by omega
    obtain ⟨l, hl⟩ := Order.le_krullDim_iff.mp he.ge
    let φ : PrimeSpectrum (A ⧸ Ideal.span {f}) → PrimeSpectrum A :=
      PrimeSpectrum.comap (Ideal.Quotient.mk _)
    have hφ : StrictMono φ := by
      refine Monotone.strictMono_of_injective (fun p p' h => Ideal.comap_mono h) ?_
      exact PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
    refine h (φ l.head) (le_antisymm (ringKrullDim_quotient_le _) ?_) ?_
    · rw [hd, prspDim, ringKrullDim_quotient, ← hl]
      refine Order.le_krullDim_iff.mpr ⟨⟨l.length, fun i => ⟨φ (l i), ?_⟩, fun i => ?_⟩, rfl⟩
      · exact hφ.monotone (l.monotone (Fin.zero_le i))
      · exact hφ (l.step i)
    · change Ideal.Quotient.mk _ f ∈ l.head.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)]
      exact zero_mem _

omit [IsNoetherianRing A] in
/-- Let `(A, m, k)` be a Noetherian local ring of dimension `d`. A system of parameters of `A` is a
sequence of `d` elements of `m` that generate an ideal of definition of `A`.

In Lean: an ideal of definition is contained in `m`, so the elements are in `m`. -/
@[book "def:hsam-parameters"]
structure HsamParameters {d : ℕ} (x : Fin d → A) : Prop where
  dim : prspDim A = d
  ideal : HsamIdealOfDefinition (Ideal.span (Set.range x))

theorem hsam_parameters_one {d : ℕ} (hd : prspDim A = d) : ∃ x : Fin d → A, HsamParameters x := by
  have h : d = hsamDelta A := by
    have h1 := hsam_dimension (A := A)
    rw [← h1.1, hd] at h1
    exact_mod_cast h1.2
  subst h
  obtain ⟨x, hx⟩ := hsam_delta_spec A
  exact ⟨x, hd, hx⟩

omit [IsNoetherianRing A] in
theorem hsam_def_map {I J : Ideal A} [IsLocalRing (A ⧸ I)] (hIJ : I ≤ J)
    (hI : I ≤ IsLocalRing.maximalIdeal A) :
    HsamIdealOfDefinition (J.map (Ideal.Quotient.mk I)) ↔ HsamIdealOfDefinition J := by
  have hm : (IsLocalRing.maximalIdeal A).map (Ideal.Quotient.mk I) =
      IsLocalRing.maximalIdeal (A ⧸ I) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hc : ∀ K : Ideal A, I ≤ K →
      (K.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) ≤ K := by
    intro K hK
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
    exact sup_le le_rfl hK
  unfold HsamIdealOfDefinition
  rw [← hm]
  constructor
  · rintro ⟨h1, N, hN, h2⟩
    refine ⟨Ideal.le_comap_map.trans ((Ideal.comap_mono h1).trans (hc _ hI)), N, hN, ?_⟩
    rw [← Ideal.map_pow] at h2
    exact Ideal.le_comap_map.trans ((Ideal.comap_mono h2).trans (hc _ hIJ))
  · rintro ⟨h1, N, hN, h2⟩
    refine ⟨Ideal.map_mono h1, N, hN, ?_⟩
    rw [← Ideal.map_pow]
    exact Ideal.map_mono h2

omit [IsLocalRing A] [IsNoetherianRing A] in
theorem hsam_span_append {i e : ℕ} (x : Fin i → A) (y : Fin e → A) :
    Ideal.span (Set.range (Fin.append x y)) =
      Ideal.span (Set.range x) ⊔ Ideal.span (Set.range y) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [Fin.append_left]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨k, rfl⟩)
    · rw [Fin.append_right]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨k, rfl⟩)
  · refine sup_le ?_ ?_ <;> rw [Ideal.span_le] <;> rintro _ ⟨k, rfl⟩
    · exact Ideal.subset_span ⟨Fin.castAdd e k, Fin.append_left x y k⟩
    · exact Ideal.subset_span ⟨Fin.natAdd i k, Fin.append_right x y k⟩

omit [IsLocalRing A] [IsNoetherianRing A] in
theorem hsam_map_append {i e : ℕ} (x : Fin i → A) (y : Fin e → A) :
    (Ideal.span (Set.range (Fin.append x y))).map (Ideal.Quotient.mk (Ideal.span (Set.range x))) =
      Ideal.span (Set.range fun j => Ideal.Quotient.mk (Ideal.span (Set.range x)) (y j)) := by
  rw [hsam_span_append, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span,
    ← Set.range_comp]
  rfl

/-- **Proposition (existence and extension of parameters).** Let `(A, m, k)` be a Noetherian local
ring of dimension `d`.

1. `A` has a system of parameters.
2. For all `x₁, …, xᵢ` in `m` we have `dim A / (x₁, …, xᵢ) ≥ d - i`.
3. Elements `x₁, …, xᵢ` of `m` with `i ≤ d` are the beginning of a system of parameters if and only
   if `dim A / (x₁, …, xᵢ) = d - i`.

In Lean: in part 2 the inequality is `d ≤ dim A / (x₁, …, xᵢ) + i`. In part 3 we write `d = i + e`,
and a system of parameters that begins with `x` is `Fin.append x y`, where `y` has `e` elements. -/
@[book "prop:hsam-parameters-exist"]
theorem hsam_parameters_exist {d : ℕ} (hd : prspDim A = d) :
    (∃ x : Fin d → A, HsamParameters x) ∧
      (∀ (i : ℕ) (x : Fin i → A), (∀ j, x j ∈ IsLocalRing.maximalIdeal A) →
        prspDim A ≤ prspDim (A ⧸ Ideal.span (Set.range x)) + i) ∧
      ∀ (i e : ℕ) (x : Fin i → A), (∀ j, x j ∈ IsLocalRing.maximalIdeal A) → d = i + e →
        ((∃ y : Fin e → A, HsamParameters (Fin.append x y)) ↔
          prspDim (A ⧸ Ideal.span (Set.range x)) = e) := by
  have two : ∀ (i : ℕ) (x : Fin i → A), (∀ j, x j ∈ IsLocalRing.maximalIdeal A) →
      prspDim A ≤ prspDim (A ⧸ Ideal.span (Set.range x)) + i := by
    classical
    intro i x hx
    have hs : ((Finset.univ.image x : Finset A) : Set A) = Set.range x := by simp
    have h := ringKrullDim_le_ringKrullDim_quotient_add_card (Finset.univ.image x) (by
      rw [hs]
      rintro _ ⟨j, rfl⟩
      rw [SetLike.mem_coe, ← Ideal.jacobson_bot]
      exact IsLocalRing.maximalIdeal_le_jacobson _ (hx j))
    rw [hs] at h
    refine h.trans (add_le_add_right ?_ _)
    have hc : (Finset.univ.image x).card ≤ i := Finset.card_image_le.trans (by simp)
    exact_mod_cast hc
  refine ⟨hsam_parameters_one hd, two, fun i e x hx hde => ?_⟩
  have hI : Ideal.span (Set.range x) ≤ IsLocalRing.maximalIdeal A := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hx j
  have : Nontrivial (A ⧸ Ideal.span (Set.range x)) := Ideal.Quotient.nontrivial_iff.mpr fun h =>
    Ideal.IsPrime.ne_top (I := IsLocalRing.maximalIdeal A) inferInstance (top_le_iff.mp (h ▸ hI))
  have : IsLocalRing (A ⧸ Ideal.span (Set.range x)) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have hle : ∀ y : Fin e → A, Ideal.span (Set.range x) ≤ Ideal.span (Set.range (Fin.append x y)) :=
    fun y => by rw [hsam_span_append]; exact le_sup_left
  constructor
  · rintro ⟨y, -, hy⟩
    have h1 := (hsam_def_map (hle y) hI).mpr hy
    rw [hsam_map_append] at h1
    have h2 := hsam_delta_le _ h1
    have h3 := hsam_dimension (A := A ⧸ Ideal.span (Set.range x))
    have h4 := two i x hx
    rw [hd, h3.1, h3.2] at h4
    have h5 : d ≤ hsamDelta (A ⧸ Ideal.span (Set.range x)) + i := by exact_mod_cast h4
    rw [h3.1, h3.2, show hsamDelta (A ⧸ Ideal.span (Set.range x)) = e by omega]
  · intro h
    obtain ⟨y', -, hy'⟩ := hsam_parameters_one h
    choose y hy using fun j => Ideal.Quotient.mk_surjective (y' j)
    obtain rfl : (fun j => Ideal.Quotient.mk (Ideal.span (Set.range x)) (y j)) = y' := funext hy
    refine ⟨y, by rw [hd, hde], (hsam_def_map (hle y) hI).mp ?_⟩
    rw [hsam_map_append]
    exact hy'

end Parameters

section Multiplicity

variable {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
variable {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M]
variable {L : Type w} [AddCommGroup L] [Module A L] [Module.Finite A L]

omit [IsNoetherianRing A] [Module.Finite A M] in
/-- Let `(A, m, k)` be a Noetherian local ring of dimension `d`, `q` an ideal of definition and `M`
a finitely generated `A`-module. The multiplicity `e(q, M)` is `d!` times the coefficient of `n^d`
in `χ_{q, M}(n)`. The number `e(A) = e(m, A)` is the multiplicity of the local ring `A`.

In Lean: `d` is the number `δ(A)`, which is `dim A` by the dimension theorem, and the value is a
rational number. By `hsam_multiplicity_nat` it is a natural number. -/
@[book "def:hsam-multiplicity"]
noncomputable def hsamMultiplicity (q : Ideal A) (M : Type v) [AddCommGroup M] [Module A M] : ℚ :=
  (hsamDelta A).factorial * (hsamPoly q M).coeff (hsamDelta A)

theorem hsam_degree_le_delta {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    (hsamPoly q M).degree ≤ hsamDelta A := by
  rw [hsam_degree_eq_maximal hq]
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A M
  exact (hsam_growth_le_of_surjective f hf).trans ((hsam_growth_pi n).trans hsam_d_le_delta)

theorem hsam_coeff_int {P : ℚ[X]} {d : ℕ} (hd : P.degree ≤ d) {h : ℕ → ℕ}
    (hP : ∃ n₀ : ℕ, ∀ n ≥ n₀, (h n : ℚ) = P.eval (n : ℚ)) :
    ∃ z : ℤ, (d.factorial : ℚ) * P.coeff d = z := by
  by_cases h0 : P.coeff d = 0
  · exact ⟨0, by rw [h0, mul_zero, Int.cast_zero]⟩
  obtain rfl : P.natDegree = d :=
    natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_of_degree_le hd) h0
  obtain ⟨n₀, hn⟩ := hP
  have h1 := congrFun P.fwdDiff_iter_degree_eq_factorial (n₀ : ℚ)
  rw [fwdDiff_iter_eq_sum_shift] at h1
  have h2 : (P.leadingCoeff • (P.natDegree.factorial : ℚ → ℚ)) (n₀ : ℚ) =
      (P.natDegree.factorial : ℚ) * P.coeff P.natDegree := by
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  rw [← h2, ← h1]
  refine ⟨∑ k ∈ Finset.range (P.natDegree + 1),
    ((-1 : ℤ) ^ (P.natDegree - k) * P.natDegree.choose k) * (h (n₀ + k) : ℤ), ?_⟩
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h3 := hn (n₀ + k) (Nat.le_add_right _ _)
  rw [Nat.cast_add] at h3
  rw [nsmul_one, ← h3, zsmul_eq_mul]
  simp only [Int.cast_mul, Int.cast_natCast]

theorem hsam_multiplicity_nat {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    ∃ e : ℕ, hsamMultiplicity q M = e := by
  obtain ⟨z, hz⟩ := hsam_coeff_int (hsam_degree_le_delta (M := M) hq) (hsam_poly_large hq)
  have h1 : 0 ≤ hsamMultiplicity q M :=
    mul_nonneg (Nat.cast_nonneg _)
      (hsam_coeff_nonneg (hsam_degree_le_delta hq) (hsam_poly_nonneg hq))
  have h2 : hsamMultiplicity q M = z := hz
  rw [h2] at h1 ⊢
  obtain ⟨e, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.cast_nonneg_iff.mp h1)
  exact ⟨e, Int.cast_natCast e⟩

theorem hsam_multiplicity_pos_iff {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    0 < hsamMultiplicity q M ↔ hsamGrowth A M = hsamDelta A := by
  obtain ⟨e, he⟩ := hsam_multiplicity_nat (M := M) hq
  have h1 : 0 < hsamMultiplicity q M ↔ hsamMultiplicity q M ≠ 0 := by
    rw [he]
    exact_mod_cast Nat.pos_iff_ne_zero
  rw [h1, hsamGrowth, ← hsam_degree_eq_maximal hq, hsamMultiplicity]
  have h2 : ((hsamDelta A).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  constructor
  · intro h
    exact le_antisymm (hsam_degree_le_delta hq) (le_degree_of_ne_zero (right_ne_zero_of_mul h))
  · exact fun h => mul_ne_zero h2 (coeff_ne_zero_of_eq_degree h)

/-- **Proposition (rules for the multiplicity), part 1.** The multiplicity `e(q, M)` is an integer
and at least `0`. It is positive if and only if `d(M) = d`. In particular `e(q, A) ≥ 1`.

In Lean: `d` is `δ(A)`, which is `dim A`. -/
@[book "prop:hsam-multiplicity-rules"]
theorem hsam_multiplicity_rules_one {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    (∃ e : ℕ, hsamMultiplicity q M = e) ∧
      (0 < hsamMultiplicity q M ↔ hsamGrowth A M = hsamDelta A) ∧ 1 ≤ hsamMultiplicity q A := by
  refine ⟨hsam_multiplicity_nat hq, hsam_multiplicity_pos_iff hq, ?_⟩
  have h1 : hsamGrowth A A = hsamDelta A := by
    refine le_antisymm hsam_d_le_delta ?_
    exact hsam_growth_le_iff.mp (hsam_dimension (A := A)).2.ge
  have h2 := (hsam_multiplicity_pos_iff (M := A) hq).mpr h1
  obtain ⟨e, he⟩ := hsam_multiplicity_nat (M := A) hq
  rw [he] at h2 ⊢
  exact_mod_cast h2

/-- **Proposition (rules for the multiplicity), part 2.** If `0 → N → M → L → 0` is exact, with
finitely generated modules, then `e(q, M) = e(q, N) + e(q, L)`. -/
@[book "prop:hsam-multiplicity-rules"]
theorem hsam_multiplicity_rules_two {N : Type*} [AddCommGroup N] [Module A N] [Module.Finite A N]
    (f : N →ₗ[A] M) (g : M →ₗ[A] L) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) {q : Ideal A} (hq : HsamIdealOfDefinition q) :
    hsamMultiplicity q M = hsamMultiplicity q N + hsamMultiplicity q L := by
  unfold hsamMultiplicity
  rw [← mul_add]
  congr 1
  rcases subsingleton_or_nontrivial N with h | h
  · have hg' : Function.Injective g := by
      rw [injective_iff_map_eq_zero]
      intro m hm
      obtain ⟨n, rfl⟩ := (hfg m).mp hm
      rw [Subsingleton.elim n 0, map_zero]
    rw [hsam_poly_of_subsingleton (M := N) hq,
      hsam_poly_congr hq (LinearEquiv.ofBijective g ⟨hg', hg⟩), coeff_zero, zero_add]
  · obtain ⟨⟨ρ, h1, h2⟩, -⟩ := hsam_additive f g hf hg hfg hq
    have h3 : ρ.coeff (hsamDelta A) = 0 := by
      refine coeff_eq_zero_of_degree_lt (h2.trans_le ?_)
      exact hsam_degree_le_delta hsam_maximal_def
    rw [h1, coeff_sub, coeff_add, h3, sub_zero, add_comm]

/-- **Proposition (rules for the multiplicity), part 3.** If `q ⊆ q'` are ideals of definition, then
`e(q, M) ≥ e(q', M)`. -/
@[book "prop:hsam-multiplicity-rules"]
theorem hsam_multiplicity_rules_three {q q' : Ideal A} (hq : HsamIdealOfDefinition q)
    (hq' : HsamIdealOfDefinition q') (h : q ≤ q') :
    hsamMultiplicity q' M ≤ hsamMultiplicity q M := by
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [← sub_nonneg, ← coeff_sub]
  refine hsam_coeff_nonneg ((degree_sub_le _ _).trans
    (max_le (hsam_degree_le_delta hq) (hsam_degree_le_delta hq'))) ?_
  obtain ⟨n₀, hn⟩ := hsam_poly_mono (M := M) (L := M) hq' hq fun n =>
    hsam_length_le_of_le hq (Ideal.pow_right_mono h n)
  exact ⟨n₀, fun n h1 => by rw [eval_sub, sub_nonneg]; exact (hn n h1).2⟩

theorem hsam_of_poly {χ : ℚ[X]} {d : ℕ} (hd : χ.degree = d)
    (h : HsamEventually (fun n => hsamLength (IsLocalRing.maximalIdeal A) A n) χ) :
    prspDim A = d ∧
      hsamMultiplicity (IsLocalRing.maximalIdeal A) A = d.factorial * χ.coeff d := by
  have h1 := hsam_poly_eq hsam_maximal_def h
  have h2 : hsamGrowth' A A = (d : ℕ) := by
    rw [hsamGrowth', hsamGrowth, h1, hd]
    rfl
  have h3 := (hsam_dimension (A := A)).2
  rw [h2] at h3
  have h4 : d = hsamDelta A := by exact_mod_cast h3
  refine ⟨(hsam_dimension (A := A)).1.trans h2, ?_⟩
  rw [hsamMultiplicity, h1, h4]

end Multiplicity

/-! ### Local rings of hypersurfaces -/

section Hypersurface

open MvPolynomial in
instance hsam_vars_maximal (k : Type u) [Field k] (r : ℕ) :
    (idealOfVars (Fin r) k).IsMaximal := by
  have h : idealOfVars (Fin r) k = RingHom.ker (constantCoeff : MvPolynomial (Fin r) k →+* k) := by
    ext p
    rw [← pow_one (idealOfVars (Fin r) k), mem_pow_idealOfVars_iff', RingHom.mem_ker]
    constructor
    · intro h
      exact h 0 (by rw [map_zero]; exact Nat.one_pos)
    · intro h x hx
      rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hx
      rw [hx]
      exact h
  rw [h]
  exact RingHom.ker_isMaximal_of_surjective _ fun a => ⟨MvPolynomial.C a, constantCoeff_C _ a⟩

/-- The local ring of the affine space of dimension `r` at the origin, the localization of
`k[x₁, …, xᵣ]` at the prime `(x₁, …, xᵣ)`. -/
abbrev HsamAffine (k : Type u) [Field k] (r : ℕ) : Type u :=
  Localization.AtPrime (MvPolynomial.idealOfVars (Fin r) k)

instance hsam_affine_noetherian (k : Type u) [Field k] (r : ℕ) :
    IsNoetherianRing (HsamAffine k r) :=
  IsLocalization.isNoetherianRing (MvPolynomial.idealOfVars (Fin r) k).primeCompl _ inferInstance

/-- The exponents of the monomials of degree less than `n`. -/
noncomputable def hsamExponents (r n : ℕ) : Finset (Fin r →₀ ℕ) :=
  (Finset.range n).biUnion fun j => Finset.finsuppAntidiag Finset.univ j

theorem hsam_mem_exponents {r n : ℕ} {d : Fin r →₀ ℕ} : d ∈ hsamExponents r n ↔ d.degree < n := by
  rw [hsamExponents, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, hj, h⟩
    rw [Finset.mem_finsuppAntidiag] at h
    rw [Finsupp.degree_eq_sum, h.1]
    exact Finset.mem_range.mp hj
  · intro h
    refine ⟨d.degree, Finset.mem_range.mpr h, ?_⟩
    rw [Finset.mem_finsuppAntidiag]
    exact ⟨(Finsupp.degree_eq_sum d).symm, Finset.subset_univ _⟩

theorem hsam_card_exponents {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (hsamExponents r n).card = (n + r - 1).choose r := by
  rw [hsamExponents, Finset.card_biUnion]
  · simp only [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ, Fintype.card_fin]
    cases n with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega)]
    | succ n =>
      rw [Nat.sum_range_multichoose, show n + 1 + r - 1 = n + r by omega]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro d h1 h2
    rw [Finset.mem_finsuppAntidiag] at h1 h2
    exact hij (h1.1.symm.trans h2.1)

variable {k : Type u} [Field k] {r : ℕ}

open MvPolynomial in
theorem hsam_poly_length (n : ℕ) :
    Module.length k (MvPolynomial (Fin r) k ⧸ idealOfVars (Fin r) k ^ n) =
      (hsamExponents r n).card := by
  classical
  let φ : MvPolynomial (Fin r) k →ₗ[k] (hsamExponents r n → k) :=
    LinearMap.pi fun d => lcoeff k d.1
  have hφ : Function.Surjective φ := by
    intro g
    refine ⟨∑ d, monomial d.1 (g d), funext fun e => ?_⟩
    change (∑ d, monomial d.1 (g d) : MvPolynomial (Fin r) k).coeff e.1 = g e
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single e]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro d _ hd
      rw [MvPolynomial.coeff_monomial, ite_eq_right fun h => hd (Subtype.ext h)]
    · exact fun h => absurd (Finset.mem_univ e) h
  have hker : LinearMap.ker φ = (idealOfVars (Fin r) k ^ n).restrictScalars k := by
    ext p
    rw [LinearMap.mem_ker, Submodule.restrictScalars_mem, mem_pow_idealOfVars_iff']
    constructor
    · exact fun h x hx => congrFun h ⟨x, hsam_mem_exponents.mpr hx⟩
    · exact fun h => funext fun d => h d.1 (hsam_mem_exponents.mp d.2)
  rw [← (((Submodule.quotEquivOfEq _ _ hker).symm.trans
    (φ.quotKerEquivOfSurjective hφ)).symm.trans
      (Submodule.Quotient.restrictScalarsEquiv k _)).length_eq, Module.length_eq_finrank,
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

theorem hsam_enat_eq_one {a b : ℕ∞} (h : 1 = a * b) : b = 1 := by
  have ha : a ≠ 0 := fun h0 => one_ne_zero (h.trans (by rw [h0, zero_mul]))
  have hb : b ≠ 0 := fun h0 => one_ne_zero (h.trans (by rw [h0, mul_zero]))
  exact le_antisymm ((le_mul_of_one_le_left zero_le
    (Order.one_le_iff_ne_zero.mpr ha)).trans h.ge) (Order.one_le_iff_ne_zero.mpr hb)

theorem hsam_affine_length (hr : 1 ≤ r) (n : ℕ) :
    Module.length (HsamAffine k r)
      (HsamAffine k r ⧸ IsLocalRing.maximalIdeal (HsamAffine k r) ^ n) =
        ((n + r - 1).choose r : ℕ) := by
  have h1 : ∀ n, Module.length k
      (HsamAffine k r ⧸ IsLocalRing.maximalIdeal (HsamAffine k r) ^ n) =
        ((n + r - 1).choose r : ℕ) := by
    intro n
    rw [← hsam_card_exponents hr, ← hsam_poly_length (k := k)]
    exact (((IsLocalization.AtPrime.equivQuotMaximalIdealPow
      (MvPolynomial.idealOfVars (Fin r) k) (HsamAffine k r) n).restrictScalars
        k).toLinearEquiv.length_eq).symm
  have h2 := fun n => IsLocalRing.length_restrictScalars k (HsamAffine k r)
    (HsamAffine k r ⧸ IsLocalRing.maximalIdeal (HsamAffine k r) ^ n)
  have h3 := h2 1
  rw [h1, show 1 + r - 1 = r by omega, Nat.choose_self, Nat.cast_one] at h3
  have h4 := h2 n
  rw [h1, hsam_enat_eq_one h3, mul_one] at h4
  exact h4.symm

theorem hsam_length_quot {R : Type u} [CommRing R] (m : Ideal R) (f : R) (s n : ℕ)
    (hf : f ∈ m ^ s) (h : ∀ a, a * f ∈ m ^ n → a ∈ m ^ (n - s)) :
    Module.length R (R ⧸ m ^ n) = Module.length R (R ⧸ m ^ (n - s)) +
      Module.length R ((R ⧸ Ideal.span {f}) ⧸
        (m ^ n • ⊤ : Submodule R (R ⧸ Ideal.span {f}))) := by
  have h1 : m ^ (n - s) ≤ Submodule.comap (LinearMap.lsmul R R f) (m ^ n) := by
    intro a ha
    have h2 := Ideal.mul_mem_mul hf ha
    rw [← pow_add] at h2
    exact Ideal.pow_le_pow_right (by omega) h2
  have h2 : (m ^ n : Submodule R R) ≤ (m ^ n • ⊤ : Submodule R (R ⧸ Ideal.span {f})).comap
      (Ideal.span {f} : Submodule R R).mkQ := by
    intro a ha
    have h3 := Submodule.smul_mem_smul ha
      (Submodule.mem_top (x := (Ideal.span {f} : Submodule R R).mkQ 1))
    rwa [← map_smul, smul_eq_mul, mul_one] at h3
  refine Module.length_eq_add_of_exact (Submodule.mapQ _ _ _ h1) (Submodule.mapQ _ _ _ h2) ?_ ?_ ?_
  · refine LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun y hy => ?_)
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ y
    have h3 : (m ^ n : Submodule R R).mkQ (f * a) = 0 := hy
    have h4 : f * a ∈ m ^ n := (Submodule.Quotient.mk_eq_zero _).mp h3
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h a (by rwa [mul_comm]))
  · intro y
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨Submodule.mkQ _ a, rfl⟩
  · intro y
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ y
    constructor
    · intro hy
      have h3 : (Ideal.span {f} : Submodule R R).mkQ b ∈
          (m ^ n • ⊤ : Submodule R (R ⧸ Ideal.span {f})) :=
        (Submodule.Quotient.mk_eq_zero _).mp hy
      have h4 : (m ^ n • ⊤ : Submodule R (R ⧸ Ideal.span {f})) =
          (m ^ n • ⊤ : Submodule R R).map (Ideal.span {f} : Submodule R R).mkQ := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
      rw [h4] at h3
      obtain ⟨b', hb', h5⟩ := h3
      have h6 : b - b' ∈ Ideal.span {f} := (Submodule.Quotient.eq _).mp h5.symm
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h6
      refine ⟨Submodule.mkQ _ c, (Submodule.Quotient.eq _).mpr ?_⟩
      have h7 : f * c - b = -b' := by
        rw [mul_comm, hc]
        ring
      have h8 : b' ∈ m ^ n := by
        rwa [SetLike.mem_coe, smul_eq_mul, Ideal.mul_top] at hb'
      change f * c - b ∈ m ^ n
      rw [h7]
      exact neg_mem h8
    · rintro ⟨y, hy⟩
      obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [← hy]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      have h3 : (Ideal.span {f} : Submodule R R).mkQ (f * c) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr
          (Ideal.mul_mem_right c _ (Ideal.mem_span_singleton_self f))
      change (Ideal.span {f} : Submodule R R).mkQ (f * c) ∈ _
      rw [h3]
      exact zero_mem _

open MvPolynomial in
theorem hsam_sub_component {c : ℕ} {g : MvPolynomial (Fin r) k}
    (hg : g ∈ idealOfVars (Fin r) k ^ c) :
    g - homogeneousComponent c g ∈ idealOfVars (Fin r) k ^ (c + 1) := by
  classical
  rw [mem_pow_idealOfVars_iff'] at hg ⊢
  intro x hx
  rw [coeff_sub, coeff_homogeneousComponent]
  split_ifs with h
  · exact sub_self _
  · rw [hg x (by omega), sub_zero]

open MvPolynomial in
theorem hsam_mem_pow_of_mul {s t : ℕ} {f p : MvPolynomial (Fin r) k}
    (hf : f ∈ idealOfVars (Fin r) k ^ s) (hf' : f ∉ idealOfVars (Fin r) k ^ (s + 1))
    (h : p * f ∈ idealOfVars (Fin r) k ^ t) : p ∈ idealOfVars (Fin r) k ^ (t - s) := by
  classical
  by_contra hp
  have hex : ∃ b, p ∉ idealOfVars (Fin r) k ^ b := ⟨t - s, hp⟩
  have hb := Nat.find_spec hex
  have hbt : Nat.find hex ≤ t - s := Nat.find_min' hex hp
  obtain ⟨a, ha⟩ : ∃ a, Nat.find hex = a + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => hb ?_
    rw [h0, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  have hpa : p ∈ idealOfVars (Fin r) k ^ a := by
    by_contra h1
    have := Nat.find_min' hex h1
    omega
  rw [ha] at hb hbt
  have hP := hsam_sub_component hpa
  have hF := hsam_sub_component hf
  have hP0 : homogeneousComponent a p ≠ 0 := fun h0 => hb (by rwa [h0, sub_zero] at hP)
  have hF0 : homogeneousComponent s f ≠ 0 := fun h0 => hf' (by rwa [h0, sub_zero] at hF)
  have hPa : homogeneousComponent a p ∈ idealOfVars (Fin r) k ^ a := by
    have h1 := sub_mem hpa (Ideal.pow_le_pow_right (Nat.le_succ a) hP)
    rwa [sub_sub_cancel] at h1
  have h1 := Ideal.mul_mem_mul hP hf
  have h2 := Ideal.mul_mem_mul hPa hF
  rw [← pow_add] at h1 h2
  have h3 : homogeneousComponent a p * homogeneousComponent s f ∈
      idealOfVars (Fin r) k ^ (a + s + 1) := by
    have h4 := sub_mem (sub_mem (Ideal.pow_le_pow_right (show a + s + 1 ≤ t by omega) h)
      (Ideal.pow_le_pow_right (show a + s + 1 ≤ a + 1 + s by omega) h1))
        (Ideal.pow_le_pow_right (show a + s + 1 ≤ a + (s + 1) by omega) h2)
    convert h4 using 1
    ring
  refine mul_ne_zero hP0 hF0 (MvPolynomial.ext _ _ fun x => ?_)
  change _ = (0 : k)
  by_cases hx : x.degree = a + s
  · exact (mem_pow_idealOfVars_iff' _ _).mp h3 x (by omega)
  · exact ((homogeneousComponent_isHomogeneous a p).mul
      (homogeneousComponent_isHomogeneous s f)).coeff_eq_zero hx

theorem hsam_algebraMap_mem {n : ℕ} {x : MvPolynomial (Fin r) k} :
    algebraMap _ (HsamAffine k r) x ∈ IsLocalRing.maximalIdeal (HsamAffine k r) ^ n ↔
      x ∈ MvPolynomial.idealOfVars (Fin r) k ^ n := by
  rw [← Ideal.mem_under,
    IsLocalization.AtPrime.under_maximalIdeal_pow (MvPolynomial.idealOfVars (Fin r) k)]

theorem hsam_hypersurface_local {s : ℕ} (hs : 1 ≤ s) {f : MvPolynomial (Fin r) k}
    (hf : f ∈ MvPolynomial.idealOfVars (Fin r) k ^ s) :
    IsLocalRing (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}) := by
  have h1 : algebraMap _ (HsamAffine k r) f ∈ IsLocalRing.maximalIdeal (HsamAffine k r) := by
    rw [← pow_one (IsLocalRing.maximalIdeal (HsamAffine k r)), hsam_algebraMap_mem]
    exact Ideal.pow_le_pow_right hs hf
  have : Nontrivial (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}) :=
    Ideal.Quotient.nontrivial_iff.mpr fun h => Ideal.IsPrime.ne_top
      (I := IsLocalRing.maximalIdeal (HsamAffine k r)) inferInstance
        (top_le_iff.mp (h ▸ (Ideal.span_singleton_le_iff_mem _).mpr h1))
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

theorem hsam_affine_hsamLength (hr : 1 ≤ r) (n : ℕ) :
    hsamLength (IsLocalRing.maximalIdeal (HsamAffine k r)) (HsamAffine k r) n =
      (n + r - 1).choose r := by
  have h : (IsLocalRing.maximalIdeal (HsamAffine k r) ^ n • ⊤ :
      Submodule (HsamAffine k r) (HsamAffine k r)) =
        IsLocalRing.maximalIdeal (HsamAffine k r) ^ n := by
    rw [smul_eq_mul, Ideal.mul_top]
  rw [hsamLength, (Submodule.quotEquivOfEq _ _ h).length_eq, hsam_affine_length hr]
  rfl

theorem hsam_hypersurface_length (hr : 1 ≤ r) {s : ℕ} {f : MvPolynomial (Fin r) k}
    (hf : f ∈ MvPolynomial.idealOfVars (Fin r) k ^ s)
    (hf' : f ∉ MvPolynomial.idealOfVars (Fin r) k ^ (s + 1))
    [IsLocalRing (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f})] (n : ℕ) :
    (n + r - 1).choose r = (n - s + r - 1).choose r +
      hsamLength (IsLocalRing.maximalIdeal
        (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}))
        (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}) n := by
  have hm : (IsLocalRing.maximalIdeal (HsamAffine k r)).map (algebraMap (HsamAffine k r)
      (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f})) =
        IsLocalRing.maximalIdeal
          (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}) :=
    IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have h1 := hsam_length_quot (IsLocalRing.maximalIdeal (HsamAffine k r))
    (algebraMap _ (HsamAffine k r) f) s n (hsam_algebraMap_mem.mpr hf) (by
      intro a ha
      obtain ⟨p, t, rfl⟩ := IsLocalization.exists_mk'_eq
        (MvPolynomial.idealOfVars (Fin r) k).primeCompl a
      rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_mem_iff,
        hsam_algebraMap_mem, mul_comm] at ha
      rw [IsLocalization.mk'_mem_iff, hsam_algebraMap_mem]
      exact hsam_mem_pow_of_mul hf hf' ha)
  rw [hsam_affine_length hr, hsam_affine_length hr] at h1
  rw [← hm, hsam_length_ring_change Ideal.Quotient.mk_surjective, hsamLength]
  have h2 := congrArg ENat.toNat h1
  have h3 : Module.length (HsamAffine k r)
      ((HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}) ⧸
        (IsLocalRing.maximalIdeal (HsamAffine k r) ^ n • ⊤ : Submodule (HsamAffine k r)
          (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}))) ≠ ⊤ :=
    hsam_length_ne_top hsam_maximal_def n
  rw [ENat.toNat_add (ENat.natCast_ne_top _) h3] at h2
  exact h2

/-- **Proposition (lengths for a hypersurface).** Let `k` be a field and `r ≥ 1`.

1. For `R = k[x₁, …, xᵣ]` localized at `(x₁, …, xᵣ)`, with maximal ideal `𝔐`, the length of
   `R / 𝔐^n` is the binomial coefficient of `n + r - 1` over `r` for all `n ≥ 0`.
2. Let `A = R / (f)`, where `f` is a polynomial of order `s ≥ 1`. Then the length of `A / m^n` is
   `C(n + r - 1, r) - C(n - s + r - 1, r)` for `n ≥ s`, and `C(n + r - 1, r)` for `n ≤ s`.

In Lean: `f` has the order `s` if `f` is in the `s`-th power of the ideal `(x₁, …, xᵣ)` and not in
the next power. -/
@[book "prop:hsam-hypersurface-lengths"]
theorem hsam_hypersurface_lengths (k : Type u) [Field k] {r : ℕ} (hr : 1 ≤ r) :
    (∀ n, hsamLength (IsLocalRing.maximalIdeal (HsamAffine k r)) (HsamAffine k r) n =
      (n + r - 1).choose r) ∧
    ∀ (f : MvPolynomial (Fin r) k) (s : ℕ), 1 ≤ s →
      f ∈ MvPolynomial.idealOfVars (Fin r) k ^ s →
      f ∉ MvPolynomial.idealOfVars (Fin r) k ^ (s + 1) →
      ∃ _ : IsLocalRing (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}), ∀ n,
        (s ≤ n → hsamLength (IsLocalRing.maximalIdeal
            (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}))
          (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}) n =
            (n + r - 1).choose r - (n - s + r - 1).choose r) ∧
        (n ≤ s → hsamLength (IsLocalRing.maximalIdeal
            (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}))
          (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}) n =
            (n + r - 1).choose r) := by
  refine ⟨hsam_affine_hsamLength hr, fun f s hs hf hf' => ?_⟩
  have hl := hsam_hypersurface_local hs hf
  refine ⟨hl, fun n => ⟨fun _ => ?_, fun hn => ?_⟩⟩
  · rw [hsam_hypersurface_length hr hf hf' n, Nat.add_sub_cancel_left]
  · have h := hsam_hypersurface_length hr hf hf' n
    rw [Nat.sub_eq_zero_of_le hn, Nat.choose_eq_zero_of_lt (by omega : 0 + r - 1 < r),
      zero_add] at h
    exact h.symm

/-- The polynomial with the values `C(n + r - 1, r)`. -/
noncomputable def hsamBinomial (r : ℕ) : ℚ[X] :=
  C ((r.factorial : ℚ)⁻¹) * ascPochhammer ℚ r

theorem hsam_binomial_eval (r n : ℕ) :
    (hsamBinomial r).eval (n : ℚ) = ((n + r - 1).choose r : ℕ) := by
  have h0 : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  rw [hsamBinomial, eval_mul, eval_C, ← ascPochhammer_eval_cast, ascPochhammer_nat_eq_ascFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose', Nat.cast_mul, inv_mul_cancel_left₀ h0]

theorem hsam_binomial_natDegree (r : ℕ) : (hsamBinomial r).natDegree = r := by
  have h0 : (r.factorial : ℚ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero r)
  rw [hsamBinomial, natDegree_C_mul h0, ascPochhammer_natDegree]

theorem hsam_binomial_coeff (r : ℕ) : (hsamBinomial r).coeff r = (r.factorial : ℚ)⁻¹ := by
  have h1 : (ascPochhammer ℚ r).coeff r = 1 := by
    have h2 := (monic_ascPochhammer ℚ r).coeff_natDegree
    rwa [ascPochhammer_natDegree] at h2
  rw [hsamBinomial, coeff_C_mul, h1, mul_one]

theorem hsam_shift_coeff {P : ℚ[X]} {m : ℕ} (hP : P.natDegree = m + 1) (c : ℚ) :
    (P - P.comp (X - C c)).coeff m = c * (m + 1) * P.coeff (m + 1) := by
  have h1 : P.comp (X - C c) = taylor (-c) P := by
    rw [taylor_apply, C_neg, sub_eq_add_neg]
  have h2 : (hasseDeriv m P).natDegree < 2 := by
    have := natDegree_hasseDeriv_le P m
    omega
  rw [coeff_sub, h1, taylor_coeff, eval_eq_sum_range' h2, Finset.sum_range_succ,
    Finset.sum_range_one, hasseDeriv_coeff, hasseDeriv_coeff, zero_add, Nat.choose_self,
    add_comm 1 m, Nat.choose_succ_self_right]
  push_cast
  ring

/-- **Proposition (multiplicity of a hypersurface).** Let `R` be the localization of
`k[x₁, …, xᵣ]` at `(x₁, …, xᵣ)`, with `r ≥ 1`, and let `f` in `k[x₁, …, xᵣ]` be nonzero of order
`s ≥ 1`. Then `e(R) = 1`, and `A = R / (f)` has dimension `r - 1` and multiplicity `e(A) = s`.

In Lean: the dimension is stated as `dim A + 1 = r`. The polynomial `f` has the order `s` if `f` is
in the `s`-th power of the ideal `(x₁, …, xᵣ)` and not in the next power. -/
@[book "prop:hsam-plane-curve"]
theorem hsam_plane_curve (k : Type u) [Field k] {r : ℕ} (hr : 1 ≤ r) :
    hsamMultiplicity (IsLocalRing.maximalIdeal (HsamAffine k r)) (HsamAffine k r) = 1 ∧
    ∀ (f : MvPolynomial (Fin r) k) (s : ℕ), 1 ≤ s →
      f ∈ MvPolynomial.idealOfVars (Fin r) k ^ s →
      f ∉ MvPolynomial.idealOfVars (Fin r) k ^ (s + 1) →
      ∃ _ : IsLocalRing (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}),
        prspDim (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}) + 1 = r ∧
        hsamMultiplicity (IsLocalRing.maximalIdeal
          (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}))
          (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}) = s := by
  have h0 : ∀ r : ℕ, (r.factorial : ℚ) ≠ 0 := fun r => by exact_mod_cast Nat.factorial_ne_zero r
  have hQ : ∀ r, hsamBinomial r ≠ 0 := fun r h => by
    have h1 := hsam_binomial_coeff r
    rw [h, coeff_zero] at h1
    exact inv_ne_zero (h0 r) h1.symm
  constructor
  · have h1 := (hsam_of_poly (A := HsamAffine k r) (χ := hsamBinomial r) (d := r)
      (by rw [degree_eq_natDegree (hQ r), hsam_binomial_natDegree])
      ⟨0, fun n _ => by
        change ((hsamLength _ _ n : ℕ) : ℚ) = _
        rw [hsam_affine_hsamLength hr, hsam_binomial_eval]⟩).2
    rw [h1, hsam_binomial_coeff, mul_inv_cancel₀ (h0 r)]
  · intro f s hs hf hf'
    have hl := hsam_hypersurface_local hs hf
    refine ⟨hl, ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
    let D : ℚ[X] := hsamBinomial (m + 1) - (hsamBinomial (m + 1)).comp (X - C (s : ℚ))
    have hc : D.coeff m = s * (m + 1) * ((m + 1).factorial : ℚ)⁻¹ := by
      rw [← hsam_binomial_coeff]
      exact hsam_shift_coeff (hsam_binomial_natDegree _) _
    have hs0 : (s : ℚ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
    have hm0 : (m + 1 : ℚ) ≠ 0 := by positivity
    have hc0 : D.coeff m ≠ 0 := by
      rw [hc]
      exact mul_ne_zero (mul_ne_zero hs0 hm0) (inv_ne_zero (h0 _))
    have hD0 : D ≠ 0 := fun h => hc0 (by rw [h, coeff_zero])
    have hD : D.degree = m := by
      refine le_antisymm ?_ (le_degree_of_ne_zero hc0)
      have h1 := hsam_shift (hQ (m + 1)) (s : ℚ)
      rw [degree_eq_natDegree (hQ (m + 1)), hsam_binomial_natDegree] at h1
      have h2 : D.degree < ((m + 1 : ℕ) : WithBot ℕ) := h1
      rw [degree_eq_natDegree hD0] at h2 ⊢
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h2)
    obtain ⟨h1, h2⟩ := hsam_of_poly
      (A := HsamAffine k (m + 1) ⧸ Ideal.span {algebraMap _ (HsamAffine k (m + 1)) f}) hD
      ⟨s, fun n hn => by
        change ((hsamLength _ _ n : ℕ) : ℚ) = _
        have h3 := congrArg (Nat.cast (R := ℚ)) (hsam_hypersurface_length hr hf hf' n)
        have h4 : ((n - s : ℕ) : ℚ) = n - s := Nat.cast_sub hn
        rw [eval_sub, eval_comp, eval_sub, eval_X, eval_C, ← h4, hsam_binomial_eval,
          hsam_binomial_eval, h3, Nat.cast_add, add_sub_cancel_left]⟩
    refine ⟨?_, ?_⟩
    · rw [h1]
      rfl
    · rw [h2, hc, Nat.factorial_succ]
      push_cast
      have := h0 m
      field_simp

end Hypersurface

/-! ### The associated graded ring of a cone and of a hypersurface -/

section GradedHom

variable {S : Type u} [CommRing S] {σ : Type*} [SetLike σ S] [AddSubgroupClass σ S] (𝒜 : ℕ → σ)
variable [GradedRing 𝒜] {B : Type w} [CommRing B]

/-- The ring homomorphism `S → B[t]` which sends `s` to `∑ φ(s_n) t^n`, where `s_n` is the part of
degree `n` of `s`. -/
noncomputable def hsamHom (φ : S →+* B) : S →+* B[X] :=
  (DirectSum.toSemiring (fun n => ((monomial n).toAddMonoidHom.comp φ.toAddMonoidHom).comp
    (AddSubmonoidClass.subtype (𝒜 n))) (by
      change monomial 0 (φ (1 : S)) = 1
      rw [map_one]
      rfl) (by
      intro i j a b
      change monomial (i + j) (φ ((a : S) * b)) = monomial i (φ a) * monomial j (φ b)
      rw [map_mul, monomial_mul_monomial])).comp
    (DirectSum.decomposeRingEquiv 𝒜 : S →+* DirectSum ℕ fun i => 𝒜 i)

theorem hsam_hom_homog (φ : S →+* B) {n : ℕ} {s : S} (hs : s ∈ 𝒜 n) :
    hsamHom 𝒜 φ s = monomial n (φ s) := by
  have h1 : DirectSum.decomposeRingEquiv 𝒜 s = DirectSum.of (fun i => 𝒜 i) n ⟨s, hs⟩ :=
    DirectSum.decompose_of_mem 𝒜 hs
  rw [hsamHom, RingHom.comp_apply, RingHom.coe_coe, h1, DirectSum.toSemiring_of]
  rfl

theorem hsam_hom_coeff (φ : S →+* B) (s : S) (n : ℕ) :
    (hsamHom 𝒜 φ s).coeff n = φ (DirectSum.decompose 𝒜 s n) := by
  induction s using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | @homogeneous i m =>
    rw [hsam_hom_homog 𝒜 φ m.2, coeff_monomial, Finsupp.single_apply]
    split_ifs with h
    · subst h
      rw [DirectSum.decompose_of_mem_same 𝒜 m.2]
    · rw [DirectSum.decompose_of_mem_ne 𝒜 m.2 h, map_zero]
  | add a b ha hb =>
    rw [map_add, coeff_add, ha, hb, ← map_add, DirectSum.decompose_add, DirectSum.add_apply]
    rfl

variable (φ : S →+* B) {I : Ideal B} (h : ∀ n, ∀ s ∈ 𝒜 n, φ s ∈ I ^ n)

/-- The ring homomorphism `S → gr_I(B)` which sends an element `s` of degree `n` to the class of
`φ(s)` in `I^n / I^{n+1}`. -/
noncomputable def hsamToGraded : S →+* hsamGraded I :=
  (Ideal.Quotient.mk _).comp ((hsamHom 𝒜 φ).codRestrict (reesAlgebra I) fun s n => by
    rw [hsam_hom_coeff]
    exact h n _ (DirectSum.decompose 𝒜 s n).2)

theorem hsam_toGraded_homog {n : ℕ} {s : S} (hs : s ∈ 𝒜 n) (hs' : φ s ∈ I ^ n) :
    hsamToGraded 𝒜 φ h s =
      Ideal.Quotient.mk _ ⟨monomial n (φ s), reesAlgebra.monomial_mem.mpr hs'⟩ :=
  congrArg (Ideal.Quotient.mk _) (Subtype.ext (hsam_hom_homog 𝒜 φ hs))

theorem hsam_toGraded_eq_zero {s : S} :
    hsamToGraded 𝒜 φ h s = 0 ↔ ∀ n, φ (DirectSum.decompose 𝒜 s n) ∈ I ^ (n + 1) := by
  refine (Ideal.Quotient.eq_zero_iff_mem.trans (mem_map_algebraMap_reesAlgebra_iff _)).trans
    (forall_congr' fun n => ?_)
  rw [← hsam_hom_coeff]
  rfl

theorem hsam_toGraded_surjective
    (h' : ∀ n, ∀ b ∈ I ^ n, ∃ s ∈ 𝒜 n, b - φ s ∈ I ^ (n + 1)) :
    Function.Surjective (hsamToGraded 𝒜 φ h) := by
  classical
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  choose t ht ht' using fun n => h' n (p.1.coeff n) (p.2 n)
  refine ⟨∑ i ∈ p.1.support, t i, Ideal.Quotient.eq.mpr
    ((mem_map_algebraMap_reesAlgebra_iff _).mpr fun n => ?_)⟩
  change (hsamHom 𝒜 φ (∑ i ∈ p.1.support, t i) - p.1).coeff n ∈ _
  have h1 : (hsamHom 𝒜 φ (∑ i ∈ p.1.support, t i)).coeff n =
      if n ∈ p.1.support then φ (t n) else 0 := by
    rw [map_sum, finsetSum_coeff, ← Finset.sum_ite_eq' p.1.support n fun i => φ (t i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsam_hom_homog 𝒜 φ (ht i), coeff_monomial, Finsupp.single_apply]
  rw [coeff_sub, h1]
  split_ifs with hn
  · rw [← neg_sub]
    exact neg_mem (ht' n)
  · rw [notMem_support_iff.mp hn, sub_zero]
    exact zero_mem _

end GradedHom

section Vertex

theorem hsam_local_approx {R : Type u} [CommRing R] (p : Ideal R) [p.IsMaximal] (n : ℕ)
    (a : Localization.AtPrime p) :
    ∃ x : R, a - algebraMap R _ x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime p) ^ n := by
  obtain ⟨y, hy⟩ := (IsLocalization.AtPrime.equivQuotMaximalIdealPow p
    (Localization.AtPrime p) n).surjective (Ideal.Quotient.mk _ a)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨x, Ideal.Quotient.eq.mp hy.symm⟩

variable {S : Type u} [CommRing S] (𝒜 : ℕ → AddSubgroup S) [GradedRing 𝒜]

theorem hsam_irrelevant_maximal (h0 : IsField (SetLike.GradeZero.subring 𝒜)) :
    (HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsMaximal := by
  rw [Ideal.isMaximal_iff]
  constructor
  · intro h1
    have h2 : (DirectSum.decompose 𝒜 (1 : S) 0 : S) = 0 := h1
    rw [DirectSum.decompose_of_mem_same 𝒜 (SetLike.GradedOne.one_mem (A := 𝒜))] at h2
    obtain ⟨a, b, hab⟩ := h0.exists_pair_ne
    exact hab (Subtype.ext (by rw [← mul_one (a : S), ← mul_one (b : S), h2, mul_zero, mul_zero]))
  · intro J x hJ hx hxJ
    have hx0 : (DirectSum.decompose 𝒜 x 0 : S) ≠ 0 := hx
    obtain ⟨b, hb⟩ := h0.mul_inv_cancel
      (a := ⟨(DirectSum.decompose 𝒜 x 0 : S), (DirectSum.decompose 𝒜 x 0).2⟩)
      (fun h => hx0 (congrArg Subtype.val h))
    have hb' : (DirectSum.decompose 𝒜 x 0 : S) * b = 1 := congrArg Subtype.val hb
    have h1 : x - DirectSum.decompose 𝒜 x 0 ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
      change (DirectSum.decompose 𝒜 (x - DirectSum.decompose 𝒜 x 0) 0 : S) = 0
      rw [DirectSum.decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub,
        DirectSum.decompose_of_mem_same 𝒜 (DirectSum.decompose 𝒜 x 0).2, sub_self]
    have h2 := J.mul_mem_right (b : S) (J.sub_mem hxJ (hJ h1))
    rwa [sub_sub_cancel, hb'] at h2

variable {𝒜}

theorem hsam_component_mem (hS : HsamGeneratedInDegreeOne 𝒜) (x : S) (n : ℕ) :
    (DirectSum.decompose 𝒜 x n : S) ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n := by
  have h1 : hsamHom 𝒜 (RingHom.id S) x ∈
      reesAlgebra (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
    have hx : x ∈ Algebra.adjoin (SetLike.GradeZero.subring 𝒜) (𝒜 1 : Set S) :=
      hS ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rw [hsam_hom_homog 𝒜 _ hx, reesAlgebra.monomial_mem, pow_one]
      exact HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 one_pos hx
    | algebraMap c =>
      change hsamHom 𝒜 (RingHom.id S) (c : S) ∈ _
      rw [hsam_hom_homog 𝒜 _ c.2, reesAlgebra.monomial_mem, pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact mul_mem hx hy
  have h2 := h1 n
  rwa [hsam_hom_coeff] at h2

theorem hsam_component_zero {x : S} {n i : ℕ}
    (hx : x ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n) (hi : i < n) :
    (DirectSum.decompose 𝒜 x i : S) = 0 := by
  have h1 : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤
      (Ideal.span {(X : S[X])}).comap (hsamHom 𝒜 (RingHom.id S)) := by
    intro y hy
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, X_dvd_iff, hsam_hom_coeff]
    exact hy
  have h2 := Ideal.le_comap_pow _ n (Ideal.pow_right_mono h1 n hx)
  rw [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.mem_span_singleton, X_pow_dvd_iff] at h2
  have h3 := h2 i hi
  rwa [hsam_hom_coeff] at h3

theorem hsam_mem_irrelevant_pow (hS : HsamGeneratedInDegreeOne 𝒜) {x : S} {n : ℕ}
    (hx : ∀ i < n, (DirectSum.decompose 𝒜 x i : S) = 0) :
    x ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n := by
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 x]
  refine Ideal.sum_mem _ fun i _ => ?_
  by_cases hi : i < n
  · rw [hx i hi]
    exact zero_mem _
  · exact Ideal.pow_le_pow_right (not_lt.mp hi) (hsam_component_mem hS x i)

/-- **Lemma (the vertex of a cone).** Let `S` be a graded ring with `S_0 = k` a field, generated by
finitely many elements of `S_1`. Then `S_+` is a maximal ideal. For `A = S_{S_+}` with maximal ideal
`m` we have `A / m^n ≅ S / S_+^n` for all `n ≥ 0`, and `gr_m(A) ≅ S`.

In Lean: the ideal `S_+` is Mathlib's `HomogeneousIdeal.irrelevant`. The generators are all the
elements of `S_1`, and there can be infinitely many. The first isomorphism is one of `S`-algebras.
The second one sends an element `s` of `S_n` to the class of `s` in `m^n / m^{n+1}`. -/
@[book "lem:hsam-vertex"]
theorem hsam_vertex (h0 : IsField (SetLike.GradeZero.subring 𝒜))
    (hS : HsamGeneratedInDegreeOne 𝒜) :
    ∃ _ : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.IsMaximal,
      (∀ n, Nonempty ((Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal ⧸
        IsLocalRing.maximalIdeal
          (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal) ^ n) ≃ₐ[S]
            (S ⧸ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n))) ∧
      ∃ e : S ≃+* hsamGraded (IsLocalRing.maximalIdeal
          (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)),
        ∀ n, ∀ s ∈ 𝒜 n, ∃ hs, e s = Ideal.Quotient.mk _
          ⟨monomial n (algebraMap S _ s), reesAlgebra.monomial_mem.mpr hs⟩ := by
  have hmax := hsam_irrelevant_maximal 𝒜 h0
  let φ := algebraMap S (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
  let m := IsLocalRing.maximalIdeal
    (Localization.AtPrime (HomogeneousIdeal.irrelevant 𝒜).toIdeal)
  have hmem : ∀ n x, φ x ∈ m ^ n ↔ x ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n := by
    intro n x
    rw [← Ideal.mem_under, IsLocalization.AtPrime.under_maximalIdeal_pow
      (HomogeneousIdeal.irrelevant 𝒜).toIdeal]
  have h1 : ∀ n, ∀ s ∈ 𝒜 n, φ s ∈ m ^ n := by
    intro n s hs
    rw [hmem, ← DirectSum.decompose_of_mem_same 𝒜 hs]
    exact hsam_component_mem hS s n
  have h2 : ∀ n, ∀ b ∈ m ^ n, ∃ s ∈ 𝒜 n, b - φ s ∈ m ^ (n + 1) := by
    intro n b hb
    obtain ⟨x, hx⟩ := hsam_local_approx (HomogeneousIdeal.irrelevant 𝒜).toIdeal (n + 1) b
    have hx' : x ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n := by
      have h3 := sub_mem hb (Ideal.pow_le_pow_right (Nat.le_succ n) hx)
      rw [sub_sub_cancel] at h3
      exact (hmem n x).mp h3
    refine ⟨DirectSum.decompose 𝒜 x n, (DirectSum.decompose 𝒜 x n).2, ?_⟩
    have h4 : x - DirectSum.decompose 𝒜 x n ∈
        (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ (n + 1) := by
      refine hsam_mem_irrelevant_pow hS fun i hi => ?_
      rw [DirectSum.decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · rw [hsam_component_zero hx' hi,
          DirectSum.decompose_of_mem_ne 𝒜 (DirectSum.decompose 𝒜 x n).2 hi.ne', sub_zero]
      · rw [DirectSum.decompose_of_mem_same 𝒜 (DirectSum.decompose 𝒜 x i).2, sub_self]
    have h5 := add_mem hx ((hmem _ _).mpr h4)
    rwa [map_sub, sub_add_sub_cancel] at h5
  refine ⟨hmax, fun n => ⟨(IsLocalization.AtPrime.equivQuotMaximalIdealPow _ _ n).symm⟩,
    RingEquiv.ofBijective (hsamToGraded 𝒜 φ h1) ⟨?_, hsam_toGraded_surjective 𝒜 φ h1 h2⟩,
    fun n s hs => ⟨h1 n s hs, hsam_toGraded_homog 𝒜 φ h1 hs (h1 n s hs)⟩⟩
  refine (injective_iff_map_eq_zero _).mpr fun s hs => ?_
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 s]
  refine Finset.sum_eq_zero fun n _ => ?_
  have h3 := hsam_component_zero
    ((hmem _ _).mp ((hsam_toGraded_eq_zero 𝒜 φ h1).mp hs n)) (Nat.lt_succ_self n)
  rwa [DirectSum.decompose_of_mem_same 𝒜 (DirectSum.decompose 𝒜 s n).2] at h3

end Vertex

section LowestForm

open MvPolynomial (homogeneousComponent homogeneousSubmodule idealOfVars)

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {r : ℕ}

theorem hsam_decompose_poly (p : MvPolynomial (Fin r) k) (n : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule (Fin r) k) p n : MvPolynomial (Fin r) k) =
      homogeneousComponent n p :=
  MvPolynomial.decomposition.decompose'_apply p n

theorem hsam_homog_mem {n : ℕ} {p : MvPolynomial (Fin r) k}
    (hp : p ∈ homogeneousSubmodule (Fin r) k n) : p ∈ idealOfVars (Fin r) k ^ n := by
  rw [MvPolynomial.mem_pow_idealOfVars_iff']
  exact fun x hx => MvPolynomial.IsHomogeneous.coeff_eq_zero hp (by omega)

theorem hsam_homog_eq_zero {n : ℕ} {p : MvPolynomial (Fin r) k}
    (hp : p ∈ homogeneousSubmodule (Fin r) k n) (hp' : p ∈ idealOfVars (Fin r) k ^ (n + 1)) :
    p = 0 := by
  refine MvPolynomial.ext _ _ fun x => ?_
  change _ = (0 : k)
  by_cases hx : x.degree = n
  · exact (MvPolynomial.mem_pow_idealOfVars_iff' _ _).mp hp' x (by omega)
  · exact MvPolynomial.IsHomogeneous.coeff_eq_zero hp hx

theorem hsam_homog_dvd {s n : ℕ} {f g c : MvPolynomial (Fin r) k}
    (hf : f ∈ idealOfVars (Fin r) k ^ s) (hf' : f ∉ idealOfVars (Fin r) k ^ (s + 1))
    (hg : g ∈ homogeneousSubmodule (Fin r) k n) (h : g - c * f ∈ idealOfVars (Fin r) k ^ (n + 1)) :
    homogeneousComponent s f ∣ g := by
  rcases lt_or_ge n s with hn | hn
  · have h1 := add_mem h (Ideal.mul_mem_left _ c (Ideal.pow_le_pow_right hn hf))
    rw [sub_add_cancel] at h1
    rw [hsam_homog_eq_zero hg h1]
    exact dvd_zero _
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h1 : c * f ∈ idealOfVars (Fin r) k ^ (t + s) := by
      have h2 := sub_mem (hsam_homog_mem hg) (Ideal.pow_le_pow_right (Nat.le_succ _) h)
      rwa [sub_sub_cancel] at h2
    have hc := hsam_mem_pow_of_mul hf hf' h1
    rw [Nat.add_sub_cancel] at hc
    have hC := hsam_sub_component hc
    have hF := hsam_sub_component hf
    have h2 := Ideal.mul_mem_mul hC hf
    have h3 := Ideal.mul_mem_mul (hsam_homog_mem (MvPolynomial.homogeneousComponent_mem t c)) hF
    rw [← pow_add] at h2 h3
    have h4 := add_mem (add_mem h (Ideal.pow_le_pow_right (show t + s + 1 ≤ t + 1 + s by omega) h2))
      (Ideal.pow_le_pow_right (show t + s + 1 ≤ t + (s + 1) by omega) h3)
    have h5 : g - homogeneousComponent t c * homogeneousComponent s f = 0 := by
      refine hsam_homog_eq_zero (n := t + s) (sub_mem hg ?_) ?_
      · exact (MvPolynomial.homogeneousComponent_isHomogeneous t c).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous s f)
      · convert h4 using 1
        ring
    exact ⟨homogeneousComponent t c, by rw [mul_comm]; exact sub_eq_zero.mp h5⟩

/-- **Lemma (lowest form of a hypersurface).** Let `R` be the localization of `k[x_1, ..., x_r]` at
`(x_1, ..., x_r)`. Let `f ∈ k[x_1, ..., x_r]` be nonzero with `f(0) = 0`, let `f_s` be its lowest
form, of degree `s ≥ 1`, and let `A = R / (f)` with maximal ideal `m`. Then
`gr_m(A) ≅ k[x_1, ..., x_r] / (f_s)`.

In Lean: the degree `s` of the lowest form is given by `f ∈ (x_1, ..., x_r)^s` and
`f ∉ (x_1, ..., x_r)^(s+1)`. The isomorphism sends the class of a form `p` of degree `n` to the
class of `p` in `m^n / m^{n+1}`. -/
@[book "lem:hsam-lowest-form"]
theorem hsam_lowest_form {s : ℕ} (hs : 1 ≤ s) {f : MvPolynomial (Fin r) k}
    (hf : f ∈ idealOfVars (Fin r) k ^ s) (hf' : f ∉ idealOfVars (Fin r) k ^ (s + 1)) :
    ∃ _ : IsLocalRing (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f}),
      ∃ e : (MvPolynomial (Fin r) k ⧸ Ideal.span {homogeneousComponent s f}) ≃+*
          hsamGraded (IsLocalRing.maximalIdeal
            (HsamAffine k r ⧸ Ideal.span {algebraMap _ (HsamAffine k r) f})),
        ∀ (n : ℕ) (p : MvPolynomial (Fin r) k), p.IsHomogeneous n →
          ∃ hp, e (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _
            ⟨monomial n (Ideal.Quotient.mk _ (algebraMap _ (HsamAffine k r) p)),
              reesAlgebra.monomial_mem.mpr hp⟩ := by
  have hloc := hsam_hypersurface_local hs hf
  let F := algebraMap _ (HsamAffine k r) f
  let M := IsLocalRing.maximalIdeal (HsamAffine k r)
  let m := IsLocalRing.maximalIdeal (HsamAffine k r ⧸ Ideal.span {F})
  let π := Ideal.Quotient.mk (Ideal.span {F})
  let φ : MvPolynomial (Fin r) k →+* HsamAffine k r ⧸ Ideal.span {F} :=
    π.comp (algebraMap _ (HsamAffine k r))
  have hm : ∀ n, m ^ n = (M ^ n).map π := by
    intro n
    rw [Ideal.map_pow]
    exact congrArg (· ^ n)
      (IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
  have h1 : ∀ n, ∀ p ∈ homogeneousSubmodule (Fin r) k n, φ p ∈ m ^ n := by
    intro n p hp
    rw [hm]
    exact Ideal.mem_map_of_mem π (hsam_algebraMap_mem.mpr (hsam_homog_mem hp))
  have h2 : ∀ n, ∀ b ∈ m ^ n, ∃ p ∈ homogeneousSubmodule (Fin r) k n,
      b - φ p ∈ m ^ (n + 1) := by
    intro n b hb
    rw [hm] at hb
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp hb
    obtain ⟨x, hx⟩ := hsam_local_approx (idealOfVars (Fin r) k) (n + 1) a
    have hx' : x ∈ idealOfVars (Fin r) k ^ n := by
      have h3 := sub_mem ha (Ideal.pow_le_pow_right (Nat.le_succ n) hx)
      rw [sub_sub_cancel] at h3
      exact hsam_algebraMap_mem.mp h3
    refine ⟨homogeneousComponent n x, MvPolynomial.homogeneousComponent_mem n x, ?_⟩
    have h5 := add_mem hx (hsam_algebraMap_mem.mpr (hsam_sub_component hx'))
    rw [map_sub, sub_add_sub_cancel] at h5
    rw [hm]
    have h6 := Ideal.mem_map_of_mem π h5
    rwa [map_sub] at h6
  have hker : RingHom.ker (hsamToGraded (homogeneousSubmodule (Fin r) k) φ h1) =
      Ideal.span {homogeneousComponent s f} := by
    refine le_antisymm (fun p hp => ?_) ?_
    · classical
      rw [← MvPolynomial.sum_homogeneousComponent p]
      refine Ideal.sum_mem _ fun n _ => Ideal.mem_span_singleton.mpr ?_
      have h3 := (hsam_toGraded_eq_zero _ φ h1).mp hp n
      rw [hsam_decompose_poly, hm] at h3
      obtain ⟨a, ha, h4⟩ :=
        (Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective).mp h3
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq.mp h4)
      obtain ⟨c', hc'⟩ := hsam_local_approx (idealOfVars (Fin r) k) (n + 1) c
      refine hsam_homog_dvd (c := -c') hf hf' (MvPolynomial.homogeneousComponent_mem n p)
        (hsam_algebraMap_mem.mp ?_)
      have h5 := sub_mem ha (Ideal.mul_mem_right F _ hc')
      convert h5 using 1
      rw [map_sub, map_mul, map_neg, sub_mul, hc]
      ring
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hsam_toGraded_eq_zero]
      intro n
      have h3 := MvPolynomial.homogeneousComponent_mem (R := k) s f
      by_cases hn : s = n
      · subst hn
        rw [DirectSum.decompose_of_mem_same _ h3, hm]
        have h4 := Ideal.mem_map_of_mem π (hsam_algebraMap_mem.mpr (hsam_sub_component hf))
        have h5 : π (algebraMap _ (HsamAffine k r) f) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self F)
        rw [map_sub, map_sub, h5, zero_sub] at h4
        exact neg_mem_iff.mp h4
      · rw [DirectSum.decompose_of_mem_ne _ h3 hn, map_zero]
        exact zero_mem _
  refine ⟨hloc, (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective
    (hsam_toGraded_surjective _ φ h1 h2)), fun n p hp => ⟨h1 n p hp, ?_⟩⟩
  exact hsam_toGraded_homog _ φ h1 hp (h1 n p hp)

end LowestForm

end Math3.A7
