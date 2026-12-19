/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Math3.Core

/-!
# F4 Chapter 7: automation

This module states and proves the results of Chapter 7 of the volume F4.

* The lemma of Farkas for a finite system of linear inequalities, strict and not strict, over an
  ordered field. The tactic `linarith` finds its coefficients, and the kernel checks them.

The proof eliminates one variable at a time, by the method of Fourier and Motzkin, as in the
book. The book eliminates the last variable, and the proof here eliminates the variable `0`.

The other definitions and propositions of the chapter describe the tactics themselves: simp sets,
normal forms, decision procedures and certificates. They are procedures of Lean, not
declarations, so they have no tie here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.F4

open Finset

namespace Farkas

universe u

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The vector `x` solves the system: `a i ⬝ᵥ x ≤ b i` for each `i`, and `a i ⬝ᵥ x < b i` for
`i ∈ J`. -/
abbrev Solves {ι : Type*} {n : ℕ} (a : ι → Fin n → K) (b : ι → K) (J : Set ι) (x : Fin n → K) :
    Prop :=
  ∀ i, a i ⬝ᵥ x ≤ b i ∧ (i ∈ J → a i ⬝ᵥ x < b i)

/-- The coefficients `l` are a certificate of Farkas for the system. -/
abbrev IsCert {ι : Type*} [Fintype ι] {n : ℕ} (a : ι → Fin n → K) (b : ι → K) (J : Set ι)
    (l : ι → K) : Prop :=
  (∀ i, 0 ≤ l i) ∧ ∑ i, l i • a i = 0 ∧
    (∑ i, l i * b i < 0 ∨ (∑ i, l i * b i = 0 ∧ ∃ i ∈ J, 0 < l i))

/-- A system with a certificate has no solution. -/
theorem not_solves_of_isCert {ι : Type*} [Fintype ι] {n : ℕ} {a : ι → Fin n → K} {b : ι → K}
    {J : Set ι} {l : ι → K} (hl : IsCert a b J l) (x : Fin n → K) : ¬Solves a b J x := by
  intro hx
  obtain ⟨hl0, hla, hlb⟩ := hl
  have key : ∑ i, l i * (a i ⬝ᵥ x) = 0 := by
    have h0 : (∑ i, l i • a i) ⬝ᵥ x = 0 := by rw [hla]; exact zero_dotProduct x
    rw [sum_dotProduct] at h0
    simp only [smul_dotProduct, smul_eq_mul] at h0
    exact h0
  have hle : ∑ i, l i * (a i ⬝ᵥ x) ≤ ∑ i, l i * b i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i).1 (hl0 i)
  rcases hlb with h | ⟨h, j, hj, hlj⟩
  · linarith
  · have hlt : ∑ i, l i * (a i ⬝ᵥ x) < ∑ i, l i * b i :=
      sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hx i).1 (hl0 i))
        ⟨j, mem_univ j, mul_lt_mul_of_pos_left ((hx j).2 hj) hlj⟩
    linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The dot product with `Fin.cons t y` splits off the variable `0`. -/
theorem dotProduct_finCons {n : ℕ} (v : Fin (n + 1) → K) (t : K) (y : Fin n → K) :
    v ⬝ᵥ (Fin.cons t y : Fin (n + 1) → K) = v 0 * t + Fin.tail v ⬝ᵥ y := by
  simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail]

/-- Between finitely many lower bounds `ℓ q` and upper bounds `u p` with `ℓ q ≤ u p`, strict when
one of the two bounds is strict, there is a point that respects each bound. -/
theorem exists_between_bounds {P N : Type*} [Finite P] [Finite N] (u : P → K) (ℓ : N → K)
    (SP : Set P) (SN : Set N) (h : ∀ p q, ℓ q ≤ u p) (hs : ∀ p q, p ∈ SP ∨ q ∈ SN → ℓ q < u p) :
    ∃ t : K, (∀ p, t ≤ u p ∧ (p ∈ SP → t < u p)) ∧ ∀ q, ℓ q ≤ t ∧ (q ∈ SN → ℓ q < t) := by
  cases nonempty_fintype P
  cases nonempty_fintype N
  rcases isEmpty_or_nonempty P with _ | _
  · rcases isEmpty_or_nonempty N with _ | _
    · exact ⟨0, fun p => isEmptyElim p, fun q => isEmptyElim q⟩
    · obtain ⟨q0, -, hq0⟩ := exists_max_image univ ℓ univ_nonempty
      refine ⟨ℓ q0 + 1, fun p => isEmptyElim p, fun q => ?_⟩
      have := hq0 q (mem_univ q)
      exact ⟨by linarith, fun _ => by linarith⟩
  · obtain ⟨p0, -, hp0⟩ := exists_min_image univ u univ_nonempty
    rcases isEmpty_or_nonempty N with _ | _
    · refine ⟨u p0 - 1, fun p => ?_, fun q => isEmptyElim q⟩
      have := hp0 p (mem_univ p)
      exact ⟨by linarith, fun _ => by linarith⟩
    · obtain ⟨q0, -, hq0⟩ := exists_max_image univ ℓ univ_nonempty
      rcases (h p0 q0).lt_or_eq with hlt | heq
      · refine ⟨(ℓ q0 + u p0) / 2, fun p => ?_, fun q => ?_⟩
        · have := hp0 p (mem_univ p)
          exact ⟨by linarith, fun _ => by linarith⟩
        · have := hq0 q (mem_univ q)
          exact ⟨by linarith, fun _ => by linarith⟩
      · refine ⟨ℓ q0, fun p => ⟨h p q0, fun hp => hs p q0 (Or.inl hp)⟩,
          fun q => ⟨hq0 q (mem_univ q), fun hq => ?_⟩⟩
        rw [heq]
        exact hs p0 q (Or.inr hq)

/-- The combined system: the row `k` is the combination of the rows `i` with the coefficients
`c k i`, without its variable `0`. -/
def combA {ι ι' : Type*} [Fintype ι] {n : ℕ} (c : ι' → ι → K) (a : ι → Fin (n + 1) → K) :
    ι' → Fin n → K :=
  fun k => Fin.tail (∑ i, c k i • a i)

/-- The right sides of the combined system. -/
def combB {ι ι' : Type*} [Fintype ι] (c : ι' → ι → K) (b : ι → K) : ι' → K :=
  fun k => ∑ i, c k i * b i

/-- The strict rows of the combined system: those with a positive coefficient at a strict row. -/
def combJ {ι ι' : Type*} (c : ι' → ι → K) (J : Set ι) : Set ι' :=
  {k | ∃ i ∈ J, 0 < c k i}

/-- A certificate of the combined system gives a certificate of the first system, when each
combination has the coefficient `0` at the variable `0`. -/
theorem isCert_of_comb {ι ι' : Type*} [Fintype ι] [Fintype ι'] {n : ℕ}
    (a : ι → Fin (n + 1) → K) (b : ι → K) (J : Set ι) (c : ι' → ι → K)
    (hc0 : ∀ k i, 0 ≤ c k i) (hcz : ∀ k, ∑ i, c k i * a i 0 = 0) (μ : ι' → K)
    (hμ : IsCert (combA c a) (combB c b) (combJ c J) μ) (l : ι → K)
    (hl : ∀ i, l i = ∑ k, μ k * c k i) : IsCert a b J l := by
  obtain ⟨hμ0, hμa, hμb⟩ := hμ
  have hb : ∑ i, l i * b i = ∑ k, μ k * combB c b k := by
    simp only [hl, combB, sum_mul, mul_sum, mul_assoc]
    exact sum_comm
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [hl]
    exact sum_nonneg fun k _ => mul_nonneg (hμ0 k) (hc0 k i)
  · funext j
    simp only [hl, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, Pi.zero_apply, mul_assoc]
    rw [sum_comm]
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · simp only [← mul_sum, hcz, mul_zero, sum_const_zero]
    · have hj := congrFun hμa j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, combA, Fin.tail, mul_sum,
        Pi.zero_apply] at hj
      exact hj
  · rw [hb]
    rcases hμb with h | ⟨h, k, hk, hμk⟩
    · exact Or.inl h
    · obtain ⟨i, hi, hci⟩ := hk
      refine Or.inr ⟨h, i, hi, ?_⟩
      rw [hl]
      exact lt_of_lt_of_le (mul_pos hμk hci)
        (single_le_sum (f := fun k => μ k * c k i) (fun k _ => mul_nonneg (hμ0 k) (hc0 k i))
          (mem_univ k))

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The row `k` of the combined system, on `y`, is the combination of the rows on `y`. -/
theorem combA_dotProduct {ι ι' : Type*} [Fintype ι] {n : ℕ} (c : ι' → ι → K)
    (a : ι → Fin (n + 1) → K) (k : ι') (y : Fin n → K) :
    combA c a k ⬝ᵥ y = ∑ i, c k i * (Fin.tail (a i) ⬝ᵥ y) := by
  have h2 : (∑ i, c k i • a i) ⬝ᵥ (Fin.cons 0 y : Fin (n + 1) → K) =
      ∑ i, c k i * (a i ⬝ᵥ (Fin.cons 0 y : Fin (n + 1) → K)) := by
    rw [sum_dotProduct]
    simp only [smul_dotProduct, smul_eq_mul]
  simp only [dotProduct_finCons, mul_zero, zero_add] at h2
  exact h2

/-- The rows of the step of Fourier and Motzkin: a pair of a row with a positive coefficient at
the variable `0` and a row with a negative one, or a row with the coefficient `0` there. -/
abbrev FMIdx {ι : Type*} {n : ℕ} (a : ι → Fin (n + 1) → K) : Type _ :=
  ({i // 0 < a i 0} × {i // a i 0 < 0}) ⊕ {i // a i 0 = 0}

/-- The coefficients of the step of Fourier and Motzkin. The pair `(p, q)` takes `-a q 0` times
the row `p` and `a p 0` times the row `q`. -/
def fmComb {ι : Type*} [DecidableEq ι] {n : ℕ} (a : ι → Fin (n + 1) → K) : FMIdx a → ι → K
  | Sum.inl pq => fun i =>
      (if i = pq.1.1 then -a pq.2.1 0 else 0) + (if i = pq.2.1 then a pq.1.1 0 else 0)
  | Sum.inr z => fun i => if i = z.1 then 1 else 0

omit [IsStrictOrderedRing K] in
theorem fmComb_inl_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (a : ι → Fin (n + 1) → K) (p : {i // 0 < a i 0}) (q : {i // a i 0 < 0}) (v : ι → K) :
    ∑ i, fmComb a (Sum.inl (p, q)) i * v i = -a q.1 0 * v p.1 + a p.1 0 * v q.1 := by
  simp only [fmComb, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ,
    ↓reduceIte]

omit [IsStrictOrderedRing K] in
theorem fmComb_inr_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (a : ι → Fin (n + 1) → K) (z : {i // a i 0 = 0}) (v : ι → K) :
    ∑ i, fmComb a (Sum.inr z) i * v i = v z.1 := by
  simp only [fmComb, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]

theorem fmComb_nonneg {ι : Type*} [DecidableEq ι] {n : ℕ} (a : ι → Fin (n + 1) → K)
    (k : FMIdx a) (i : ι) : 0 ≤ fmComb a k i := by
  rcases k with ⟨p, q⟩ | z
  · have hp := p.2
    have hq := q.2
    simp only [fmComb]
    split_ifs <;> linarith
  · simp only [fmComb]
    split_ifs <;> linarith

omit [IsStrictOrderedRing K] in
theorem fmComb_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (a : ι → Fin (n + 1) → K) (k : FMIdx a) : ∑ i, fmComb a k i * a i 0 = 0 := by
  rcases k with ⟨p, q⟩ | z
  · rw [fmComb_inl_sum]
    ring
  · rw [fmComb_inr_sum]
    exact z.2

/-- A solution of the system after the step of Fourier and Motzkin extends to a solution of the
system before it. -/
theorem solves_of_fm {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (a : ι → Fin (n + 1) → K) (b : ι → K) (J : Set ι) (y : Fin n → K)
    (hy : Solves (combA (fmComb a) a) (combB (fmComb a) b) (combJ (fmComb a) J) y) :
    ∃ t : K, Solves a b J (Fin.cons t y) := by
  let g : ι → K := fun i => Fin.tail (a i) ⬝ᵥ y
  have hrow : ∀ k, ∑ i, fmComb a k i * g i ≤ ∑ i, fmComb a k i * b i ∧
      (k ∈ combJ (fmComb a) J → ∑ i, fmComb a k i * g i < ∑ i, fmComb a k i * b i) := by
    intro k
    have := hy k
    rw [combA_dotProduct] at this
    exact this
  let u : {i // 0 < a i 0} → K := fun p => (b p.1 - g p.1) / a p.1 0
  let ℓ : {i // a i 0 < 0} → K := fun q => (b q.1 - g q.1) / a q.1 0
  have hu : ∀ p, u p * a p.1 0 = b p.1 - g p.1 := fun p => div_mul_cancel₀ _ p.2.ne'
  have hl : ∀ q, ℓ q * a q.1 0 = b q.1 - g q.1 := fun q => div_mul_cancel₀ _ q.2.ne
  have hkey : ∀ p q, a p.1 0 * -a q.1 0 * (u p - ℓ q) =
      (∑ i, fmComb a (Sum.inl (p, q)) i * b i) - ∑ i, fmComb a (Sum.inl (p, q)) i * g i := by
    intro p q
    rw [fmComb_inl_sum, fmComb_inl_sum]
    linear_combination (-a q.1 0) * hu p + a p.1 0 * hl q
  have hpos : ∀ (p : {i // 0 < a i 0}) (q : {i // a i 0 < 0}), 0 < a p.1 0 * -a q.1 0 :=
    fun p q => mul_pos p.2 (neg_pos.mpr q.2)
  have hne : ∀ (p : {i // 0 < a i 0}) (q : {i // a i 0 < 0}), p.1 ≠ q.1 := by
    intro p q hpq
    have h1 := p.2
    have h2 := q.2
    rw [hpq] at h1
    linarith
  obtain ⟨t, ht1, ht2⟩ := exists_between_bounds u ℓ {p | p.1 ∈ J} {q | q.1 ∈ J}
    (fun p q => by
      have h := hkey p q
      have hr := (hrow (Sum.inl (p, q))).1
      have h0 : 0 ≤ a p.1 0 * -a q.1 0 * (u p - ℓ q) := by rw [h]; linarith
      exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (hpos p q)).mp h0))
    (fun p q hpq => by
      have hJ : ∃ j ∈ J, 0 < fmComb a (Sum.inl (p, q)) j := by
        rcases hpq with hp | hq
        · refine ⟨p.1, hp, ?_⟩
          have e : fmComb a (Sum.inl (p, q)) p.1 = -a q.1 0 := by simp [fmComb, hne p q]
          rw [e]
          exact neg_pos.mpr q.2
        · refine ⟨q.1, hq, ?_⟩
          have e : fmComb a (Sum.inl (p, q)) q.1 = a p.1 0 := by
            simp [fmComb, (hne p q).symm]
          rw [e]
          exact p.2
      have h := hkey p q
      have hr := (hrow (Sum.inl (p, q))).2 hJ
      have h0 : 0 < a p.1 0 * -a q.1 0 * (u p - ℓ q) := by rw [h]; linarith
      exact sub_pos.mp ((mul_pos_iff_of_pos_left (hpos p q)).mp h0))
  refine ⟨t, fun i => ?_⟩
  rw [dotProduct_finCons]
  have hgi : Fin.tail (a i) ⬝ᵥ y = g i := rfl
  rw [hgi]
  rcases lt_trichotomy (a i 0) 0 with hneg | hzero | hposi
  · obtain ⟨h1, h2⟩ := ht2 ⟨i, hneg⟩
    have e : ℓ ⟨i, hneg⟩ * a i 0 = b i - g i := hl ⟨i, hneg⟩
    refine ⟨?_, fun hi => ?_⟩
    · have := mul_le_mul_of_nonpos_left h1 hneg.le
      linarith
    · have := mul_lt_mul_of_neg_left (h2 hi) hneg
      linarith
  · have hr := hrow (Sum.inr ⟨i, hzero⟩)
    rw [fmComb_inr_sum, fmComb_inr_sum] at hr
    refine ⟨by rw [hzero, zero_mul, zero_add]; exact hr.1, fun hi => ?_⟩
    rw [hzero, zero_mul, zero_add]
    have hJ : ∃ j ∈ J, 0 < fmComb a (Sum.inr ⟨i, hzero⟩) j := ⟨i, hi, by simp [fmComb]⟩
    exact hr.2 hJ
  · obtain ⟨h1, h2⟩ := ht1 ⟨i, hposi⟩
    have e : u ⟨i, hposi⟩ * a i 0 = b i - g i := hu ⟨i, hposi⟩
    refine ⟨?_, fun hi => ?_⟩
    · have := mul_le_mul_of_nonneg_left h1 hposi.le
      linarith
    · have := mul_lt_mul_of_pos_left (h2 hi) hposi
      linarith

/-- The hard direction of the lemma of Farkas, by induction on the number of variables. -/
theorem exists_isCert (n : ℕ) : ∀ {ι : Type u} [Fintype ι] (a : ι → Fin n → K) (b : ι → K)
    (J : Set ι), (¬∃ x, Solves a b J x) → ∃ l, IsCert a b J l := by
  induction n with
  | zero =>
    intro ι _ a b J h
    classical
    have hex : ∃ i, ¬(0 ≤ b i ∧ (i ∈ J → 0 < b i)) := by
      by_contra hall
      apply h
      refine ⟨0, fun i => ?_⟩
      rw [dotProduct_zero]
      by_contra hi
      exact hall ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    have hsum : ∑ j, (Pi.single i (1 : K) : ι → K) j * b j = b i := by
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
    refine ⟨Pi.single i 1, fun j => ?_, Subsingleton.elim _ _, ?_⟩
    · by_cases hj : j = i
      · subst hj
        simp
      · simp [hj]
    · rw [hsum]
      rcases lt_or_ge (b i) 0 with hneg | hnn
      · exact Or.inl hneg
      · by_cases hiJ : i ∈ J
        · have hb : ¬0 < b i := fun hb => hi ⟨hnn, fun _ => hb⟩
          exact Or.inr ⟨le_antisymm (not_lt.mp hb) hnn, i, hiJ, by simp⟩
        · exact (hi ⟨hnn, fun h' => absurd h' hiJ⟩).elim
  | succ n ih =>
    intro ι _ a b J h
    classical
    have hno : ¬∃ y, Solves (combA (fmComb a) a) (combB (fmComb a) b) (combJ (fmComb a) J) y := by
      rintro ⟨y, hy⟩
      obtain ⟨t, ht⟩ := solves_of_fm a b J y hy
      exact h ⟨_, ht⟩
    obtain ⟨μ, hμ⟩ := ih _ _ _ hno
    exact ⟨_, isCert_of_comb a b J (fmComb a) (fmComb_nonneg a) (fmComb_zero a) μ hμ _
      (fun _ => rfl)⟩

end Farkas

/-- **Theorem (Farkas).** Let `K` be an ordered field, and let `a i ⬝ᵥ x ≤ b i` for each `i`,
with `a i ⬝ᵥ x < b i` for `i ∈ J`, be a finite system of linear inequalities in `x : Fin n → K`.
The system has no solution if and only if there are `l i ≥ 0` with `∑ i, l i • a i = 0` and
either `∑ i, l i * b i < 0`, or `∑ i, l i * b i = 0` and `l i > 0` for some `i ∈ J`. -/
@[book "thm:auto-farkas"]
theorem farkas {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι : Type*}
    [Fintype ι] {n : ℕ} (a : ι → Fin n → K) (b : ι → K) (J : Set ι) :
    (¬∃ x : Fin n → K, ∀ i, a i ⬝ᵥ x ≤ b i ∧ (i ∈ J → a i ⬝ᵥ x < b i)) ↔
      ∃ l : ι → K, (∀ i, 0 ≤ l i) ∧ ∑ i, l i • a i = 0 ∧
        (∑ i, l i * b i < 0 ∨ (∑ i, l i * b i = 0 ∧ ∃ i ∈ J, 0 < l i)) :=
  ⟨Farkas.exists_isCert n a b J, fun ⟨_, hl⟩ ⟨x, hx⟩ => Farkas.not_solves_of_isCert hl x hx⟩

end Math3.F4
