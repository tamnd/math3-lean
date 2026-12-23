/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Math3.Core

/-!
# D5 Chapter 5: finite fields for coding

This module states and proves results of Chapter 5 of the volume D5.

* Primitive polynomials, `IsPrimitivePolyBook`: the test by powers of `x` modulo `f`, and their
  number `φ(q ^ m - 1) / m`.
* Multiplication by tables of powers and logarithms (`expTableBook`, `logTableBook`,
  `tableMulBook`) and the Zech logarithm `zechBook`, each with a theorem that it computes what
  the book says when `g` generates the group of units.
* Cyclotomic cosets `cycCosetBook` and the algorithm `cosetsBook` that lists them.
* The trace: it is linear and onto, each fibre has `q ^ (m - 1)` elements, `Tr (a ^ q) = Tr a`,
  every linear functional is `x ↦ Tr (a x)` for one `a`, and every basis has one trace dual basis.
* The Fourier transform `dftBook` over a field, its inverse, the algorithm by Horner's rule,
  convolution, and the test for words over the small field by conjugate values.
* Euclid's algorithm `euclidRowsBook` on polynomials and the Chien search `chienBook`.

Not stated here: the algorithm that tests if a polynomial is primitive, the theorem on shift
registers with the longest period, the splitting field of `x ^ n - 1`, the degree of the minimal
polynomial `M_s` as the size of its coset, the factorization of `x ^ n - 1` into the `M_s`, Blahut's
theorem on weight and linear complexity, and the degrees `deg t_i + deg r_(i-1) = deg a` in Euclid's
algorithm.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.D5

open Finset Polynomial

section Primitive

universe u

/-- **Primitive polynomial over a finite field.** A primitive polynomial over a finite field
`𝔽_q`, of degree `m ≥ 1`, is the minimal polynomial over `𝔽_q` of a generator of the group
`𝔽_(q ^ m)ˣ`.

In Lean: the field `𝔽_(q ^ m)` is any finite field `K` that is an algebra over `F`, and a
generator of `Kˣ` is an element `g` of order `|K| - 1`. The degree `m` is not a parameter: it is
the degree of `K` over `F`. -/
@[book "def:ffc-primitive-polynomial"]
def IsPrimitivePolyBook {F : Type u} [Field F] [Fintype F] (f : F[X]) : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : Fintype K) (_ : Algebra F K) (g : K),
    orderOf g = Fintype.card K - 1 ∧ minpoly F g = f

end Primitive

section Tables

variable {K : Type*} [Field K] [DecidableEq K]

omit [DecidableEq K] in
/-- An element of order `|K| - 1` is not zero. -/
theorem ne_zero_of_orderOf_book [Fintype K] {g : K} (hg : orderOf g = Fintype.card K - 1) :
    g ≠ 0 := by
  have hcard : 1 < Fintype.card K := Fintype.one_lt_card
  rintro rfl
  have h1 := pow_orderOf_eq_one (0 : K)
  rw [hg, zero_pow (by omega)] at h1
  exact zero_ne_one h1

omit [DecidableEq K] in
/-- If `g` has order `|K| - 1`, every nonzero `a` is `g ^ k` for some `k < |K| - 1`. -/
theorem exists_pow_eq_of_orderOf_book [Fintype K] {g a : K}
    (hg : orderOf g = Fintype.card K - 1) (ha : a ≠ 0) :
    ∃ k < Fintype.card K - 1, g ^ k = a := by
  classical
  have hg0 := ne_zero_of_orderOf_book hg
  have hsub : (range (Fintype.card K - 1)).image (g ^ ·) ⊆ univ.erase 0 := by
    intro y hy
    obtain ⟨k, -, rfl⟩ := mem_image.1 hy
    exact mem_erase.2 ⟨pow_ne_zero _ hg0, mem_univ _⟩
  have hcard : (univ.erase (0 : K)).card ≤ ((range (Fintype.card K - 1)).image (g ^ ·)).card := by
    rw [card_image_of_injOn, card_erase_of_mem (mem_univ _), card_range, card_univ]
    intro i hi j hj hij
    refine pow_injOn_Iio_orderOf (Set.mem_Iio.2 ?_) (Set.mem_Iio.2 ?_) hij
    · rw [hg]; exact mem_range.1 hi
    · rw [hg]; exact mem_range.1 hj
  have heq := eq_of_subset_of_card_le hsub hcard
  have hmem : a ∈ (range (Fintype.card K - 1)).image (g ^ ·) := by
    rw [heq]; exact mem_erase.2 ⟨ha, mem_univ _⟩
  obtain ⟨k, hk, rfl⟩ := mem_image.1 hmem
  exact ⟨k, mem_range.1 hk, rfl⟩

/-- The table `exp` of the algorithm: `exp[k] = g ^ k` for `k < 2 n`, where `n = q - 1`. -/
@[book "alg:ffc-tables"]
def expTableBook (g : K) (n : ℕ) : List K := (List.range (2 * n)).map (g ^ ·)

/-- The table `log` of the algorithm: `log[a]` is the first `k < n` with `g ^ k = a`. -/
@[book "alg:ffc-tables"]
def logTableBook (g : K) (n : ℕ) (a : K) : ℕ := ((List.range n).map (g ^ ·)).idxOf a

/-- **Multiplication by tables.** Input: a field with `q` elements and a generator `g`. The
product of `a` and `b` is `0` if `a = 0` or `b = 0`, and else `exp[log[a] + log[b]]`.

In Lean: the tables are the lists `expTableBook g n` and `logTableBook g n` with `n = q - 1`;
they are computed from the powers `g ^ k` and not by the loop that multiplies by `g` once in
each step. -/
@[book "alg:ffc-tables"]
def tableMulBook (g : K) (n : ℕ) (a b : K) : K :=
  if a = 0 ∨ b = 0 then 0 else (expTableBook g n).getD (logTableBook g n a + logTableBook g n b) 0

/-- The logarithm of the table: for `g` of order `|K| - 1` and `a ≠ 0`, `log[a] < q - 1` and
`g ^ log[a] = a`. -/
theorem logTableBook_spec [Fintype K] {g a : K} (hg : orderOf g = Fintype.card K - 1)
    (ha : a ≠ 0) :
    logTableBook g (Fintype.card K - 1) a < Fintype.card K - 1 ∧
      g ^ logTableBook g (Fintype.card K - 1) a = a := by
  obtain ⟨k, hk, rfl⟩ := exists_pow_eq_of_orderOf_book hg ha
  have hmem : g ^ k ∈ (List.range (Fintype.card K - 1)).map (g ^ ·) :=
    List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩
  have hlt := List.idxOf_lt_length_of_mem hmem
  have hget := List.getElem_idxOf hlt
  rw [List.getElem_map, List.getElem_range] at hget
  simp only [List.length_map, List.length_range] at hlt
  exact ⟨hlt, hget⟩

/-- The tables multiply: if `g` generates `Kˣ`, then `tableMulBook` gives the product. -/
@[book "alg:ffc-tables"]
theorem tableMulBook_eq [Fintype K] {g : K} (hg : orderOf g = Fintype.card K - 1) (a b : K) :
    tableMulBook g (Fintype.card K - 1) a b = a * b := by
  unfold tableMulBook
  split_ifs with h
  · rcases h with rfl | rfl <;> simp
  · simp only [not_or] at h
    obtain ⟨hla, hpa⟩ := logTableBook_spec hg h.1
    obtain ⟨hlb, hpb⟩ := logTableBook_spec hg h.2
    rw [expTableBook, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega)]
    simp [pow_add, hpa, hpb]

/-- **Zech logarithm.** Let `g` be a generator of `𝔽_qˣ`, and let `i` be a residue modulo
`q - 1` with `g ^ i ≠ -1`. The Zech logarithm `Z(i)` is the residue modulo `q - 1` with
`g ^ Z(i) = 1 + g ^ i`.

In Lean: `zechBook g n i` is `none` when `1 + g ^ i = 0`, and else `some` of the logarithm of
`1 + g ^ i` from the table; `zechBook_spec` shows that this is the residue of the book. -/
@[book "def:ffc-zech"]
def zechBook (g : K) (n : ℕ) (i : ZMod n) : Option (ZMod n) :=
  if 1 + g ^ i.val = 0 then none else some (logTableBook g n (1 + g ^ i.val))

/-- For `g` of order `|K| - 1`, the Zech logarithm of `i` is undefined exactly when
`g ^ i = -1`, and else it is the one residue `z` with `g ^ z = 1 + g ^ i`. -/
theorem zechBook_spec [Fintype K] {g : K} (hg : orderOf g = Fintype.card K - 1)
    (i z : ZMod (Fintype.card K - 1)) :
    (zechBook g _ i = none ↔ g ^ i.val = -1) ∧
      (zechBook g _ i = some z ↔ g ^ z.val = 1 + g ^ i.val) := by
  have : NeZero (Fintype.card K - 1) :=
    ⟨by have := Fintype.one_lt_card (α := K); omega⟩
  have h0 : ∀ y : K, 1 + y = 0 ↔ y = -1 := fun y => by
    constructor <;> intro h <;> linear_combination h
  have hg0 := ne_zero_of_orderOf_book hg
  refine ⟨?_, ?_⟩
  · unfold zechBook
    split_ifs with h
    · simpa using (h0 _).1 h
    · exact ⟨(fun h' => nomatch h'), fun h' => absurd ((h0 _).2 h') h⟩
  · unfold zechBook
    split_ifs with h
    · refine ⟨(fun h' => nomatch h'), fun h' => absurd (h'.trans h) (pow_ne_zero _ hg0)⟩
    · obtain ⟨hlt, hpow⟩ := logTableBook_spec hg h
      constructor
      · intro hz
        rw [← Option.some.inj hz, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, hpow]
      · intro hz
        congr 1
        rw [← ZMod.natCast_zmod_val z]
        congr 1
        refine pow_injOn_Iio_orderOf (Set.mem_Iio.2 ?_) (Set.mem_Iio.2 ?_) (hpow.trans hz.symm)
        · rw [hg]; exact hlt
        · rw [hg]; exact ZMod.val_lt z

end Tables

section Cosets

/-- **Cyclotomic coset.** Let `gcd(n, q) = 1`. The cyclotomic coset of `q` modulo `n` that
contains `s` is the set `K_s = {s, q s, q ^ 2 s, …} ⊆ ℤ/nℤ`.

In Lean: `cycCosetBook q n s` is the set of the `s q ^ k` with `k < n`; the theorem
`mem_cycCosetBook` shows that these are all the `s q ^ k` when `gcd(n, q) = 1`. -/
@[book "def:ffc-cyclotomic-coset"]
def cycCosetBook (q n : ℕ) (s : ZMod n) : Finset (ZMod n) :=
  (range n).image fun k => s * (q : ZMod n) ^ k

theorem mem_cycCosetBook {q n : ℕ} [NeZero n] (hq : Nat.Coprime q n) {s x : ZMod n} :
    x ∈ cycCosetBook q n s ↔ ∃ k : ℕ, x = s * (q : ZMod n) ^ k := by
  constructor
  · intro hx
    obtain ⟨k, -, rfl⟩ := mem_image.1 hx
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    set u := ZMod.unitOfCoprime q hq
    have hu : (u : ZMod n) = q := ZMod.coe_unitOfCoprime q hq
    have hpos : 0 < orderOf u := orderOf_pos u
    have hle : orderOf u ≤ n := orderOf_le_card_univ.trans
      (by rw [ZMod.card_units_eq_totient]; exact Nat.totient_le n)
    refine mem_image.2 ⟨k % orderOf u, mem_range.2 ((Nat.mod_lt _ hpos).trans_le hle), ?_⟩
    rw [← hu, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, pow_mod_orderOf]

theorem self_mem_cycCosetBook {q n : ℕ} [NeZero n] (s : ZMod n) : s ∈ cycCosetBook q n s :=
  mem_image.2 ⟨0, mem_range.2 (Nat.pos_of_ne_zero (NeZero.ne n)), by simp⟩

/-- One step of the algorithm: skip `s` if an earlier coset contains it, else append `K_s`. -/
def cosetsStepBook (q n : ℕ) (acc : List (Finset (ZMod n))) (s : ℕ) : List (Finset (ZMod n)) :=
  if acc.any (fun c => decide ((s : ZMod n) ∈ c)) then acc else acc ++ [cycCosetBook q n s]

/-- **Cyclotomic cosets.** Input: `q` and `n` with `gcd(n, q) = 1`. For `s = 0, …, n - 1`, if
`s` is not marked, follow `i ↦ q i mod n` from `s`, mark the elements met, and output them as
one coset.

In Lean: a residue counts as marked when an earlier output contains it, and an output is
computed as `cycCosetBook q n s`. -/
@[book "alg:ffc-cosets"]
def cosetsBook (q n : ℕ) : List (Finset (ZMod n)) := (List.range n).foldl (cosetsStepBook q n) []

theorem foldl_cosetsStepBook {q n : ℕ} [NeZero n] (l : List ℕ) :
    ∀ acc : List (Finset (ZMod n)), (∀ c ∈ acc, ∃ s : ZMod n, c = cycCosetBook q n s) →
      (∀ c ∈ l.foldl (cosetsStepBook q n) acc, ∃ s : ZMod n, c = cycCosetBook q n s) ∧
      (∀ c ∈ acc, c ∈ l.foldl (cosetsStepBook q n) acc) ∧
      ∀ s ∈ l, ∃ c ∈ l.foldl (cosetsStepBook q n) acc, (s : ZMod n) ∈ c := by
  induction l with
  | nil => intro acc h; exact ⟨h, fun c hc => hc, fun s hs => absurd hs List.not_mem_nil⟩
  | cons s l ih =>
    intro acc hacc
    set acc' := cosetsStepBook q n acc s with hacc'
    have hsub : ∀ c ∈ acc, c ∈ acc' := by
      intro c hc
      rw [hacc', cosetsStepBook]
      split_ifs
      · exact hc
      · exact List.mem_append_left _ hc
    have hcos : ∀ c ∈ acc', ∃ t : ZMod n, c = cycCosetBook q n t := by
      intro c hc
      rw [hacc', cosetsStepBook] at hc
      split_ifs at hc
      · exact hacc c hc
      · rcases List.mem_append.1 hc with hc | hc
        · exact hacc c hc
        · exact ⟨s, List.mem_singleton.1 hc⟩
    have hs : ∃ c ∈ acc', (s : ZMod n) ∈ c := by
      rw [hacc', cosetsStepBook]
      split_ifs with h
      · obtain ⟨c, hc, hsc⟩ := List.any_eq_true.1 h
        exact ⟨c, hc, of_decide_eq_true hsc⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _),
          self_mem_cycCosetBook _⟩
    obtain ⟨h1, h2, h3⟩ := ih acc' hcos
    refine ⟨h1, fun c hc => h2 c (hsub c hc), fun t ht => ?_⟩
    rcases List.mem_cons.1 ht with rfl | ht
    · obtain ⟨c, hc, htc⟩ := hs
      exact ⟨c, h2 c hc, htc⟩
    · exact h3 t ht

/-- The algorithm is correct: every output is a cyclotomic coset `K_s`, and every residue modulo
`n` lies in some output. -/
@[book "alg:ffc-cosets"]
theorem cosetsBook_spec (q n : ℕ) [NeZero n] :
    (∀ c ∈ cosetsBook q n, ∃ s : ZMod n, c = cycCosetBook q n s) ∧
      ∀ x : ZMod n, ∃ c ∈ cosetsBook q n, x ∈ c := by
  obtain ⟨h1, -, h3⟩ := foldl_cosetsStepBook (q := q) (n := n) (List.range n) [] (by simp)
  refine ⟨h1, fun x => ?_⟩
  obtain ⟨c, hc, hxc⟩ := h3 x.val (List.mem_range.2 (ZMod.val_lt x))
  rw [ZMod.natCast_zmod_val] at hxc
  exact ⟨c, hc, hxc⟩

end Cosets

section Trace

variable (F K : Type*) [Field F] [Field K] [Algebra F K]

/-- **The trace is linear and onto.** The trace `Tr : F → 𝔽_q` is `𝔽_q`-linear, and it takes
each value in `𝔽_q` exactly `q ^ (m - 1)` times. For every `a`, `Tr (a ^ q) = Tr a`.

In Lean: the book's `F = 𝔽_(q ^ m)` is `K` and `𝔽_q` is `F`, with `m` the degree of `K` over
`F`; that the trace is linear is its type `K →ₗ[F] F`. -/
@[book "prop:ffc-trace-onto"]
theorem trace_onto_book [Fintype F] [Fintype K] [DecidableEq F] :
    Function.Surjective (Algebra.trace F K) ∧
      (∀ c : F, #{x : K | Algebra.trace F K x = c} = Fintype.card F ^ (Module.finrank F K - 1)) ∧
      ∀ a : K, Algebra.trace F K (a ^ Fintype.card F) = Algebra.trace F K a := by
  classical
  have hsurj := Algebra.trace_surjective F K
  refine ⟨hsurj, fun c => ?_, fun a => ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hsurj c
    have hker : Module.finrank F (LinearMap.ker (Algebra.trace F K)) =
        Module.finrank F K - 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker (Algebra.trace F K)
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self] at h1
      omega
    rw [← hker, ← Module.card_eq_pow_finrank, ← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun x => ⟨x.1 - x₀, by simp [LinearMap.mem_ker, x.2, hx₀]⟩
        invFun := fun y => ⟨y.1 + x₀, by
          have := LinearMap.mem_ker.1 y.2
          simp [this, hx₀]⟩
        left_inv := fun x => by ext; simp
        right_inv := fun y => by ext; simp }
  · exact Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic F K) a

/-- **Functionals and the trace.** For every `𝔽_q`-linear map `λ : F → 𝔽_q` there is exactly one
`a ∈ F` with `λ(x) = Tr(a x)` for all `x ∈ F`.

In Lean: the book's `F` is `K` and `𝔽_q` is `F`. -/
@[book "thm:ffc-trace-functionals"]
theorem trace_functionals_book [Finite F] [Finite K] (l : K →ₗ[F] F) :
    ∃! a : K, ∀ x : K, l x = Algebra.trace F K (a * x) := by
  cases nonempty_fintype F
  cases nonempty_fintype K
  set B := Algebra.traceForm F K
  have hB := traceForm_nondegenerate F K
  refine ⟨(B.toDual hB).symm l, fun x => ?_, fun a ha => ?_⟩
  · rw [← Algebra.traceForm_apply, LinearMap.BilinForm.apply_toDual_symm_apply]
  · apply (B.toDual hB).injective
    rw [LinearEquiv.apply_symm_apply]
    ext x
    rw [LinearMap.BilinForm.toDual_def, Algebra.traceForm_apply, ha x]

/-- **Trace dual basis.** Let `β_1, …, β_m` be a basis of `F` over `𝔽_q`. A trace dual basis of
it is a list `γ_1, …, γ_m` in `F` where `Tr(γ_i β_j)` is `1` for `i = j` and `0` for `i ≠ j`.

In Lean: the book's `F` is `K` and `𝔽_q` is `F`; the basis is indexed by any finite type. -/
@[book "def:ffc-trace-dual"]
def IsTraceDualBook {ι : Type*} [DecidableEq ι] (b : Module.Basis ι F K) (c : ι → K) : Prop :=
  ∀ i j, Algebra.trace F K (c i * b j) = if i = j then 1 else 0

/-- **Trace dual bases exist and are unique.** Each basis `β_1, …, β_m` of `F` over `𝔽_q` has
exactly one trace dual basis `γ_1, …, γ_m`. It is a basis of `F` over `𝔽_q`, and for all
`x ∈ F`, `x = Tr(γ_1 x) β_1 + ⋯ + Tr(γ_m x) β_m`.

In Lean: the book's `F` is `K` and `𝔽_q` is `F`. The trace dual basis is the basis `b'`, and any
list `c` with the property of `IsTraceDualBook` is `b'`. -/
@[book "prop:ffc-trace-dual"]
theorem trace_dual_book [Finite F] [Finite K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι F K) :
    ∃ b' : Module.Basis ι F K, IsTraceDualBook F K b b' ∧
      (∀ c : ι → K, IsTraceDualBook F K b c → c = b') ∧
      ∀ x : K, x = ∑ i, Algebra.trace F K (b' i * x) • b i := by
  cases nonempty_fintype F
  cases nonempty_fintype K
  refine ⟨b.traceDual, fun i j => ?_, fun c hc => ?_, fun x => ?_⟩
  · rw [Module.Basis.trace_traceDual_mul]
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h, h.symm]
  · have h : b.traceDual = c := Module.Basis.traceDual_eq_iff.2 fun i j => by
      rw [Algebra.traceForm_apply, hc i j]
      rcases eq_or_ne i j with rfl | h
      · simp
      · simp [h, h.symm]
    rw [← h]
  · conv_lhs => rw [← b.sum_repr x]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    have h := Module.Basis.traceDual_repr_apply b.traceDual x i
    rw [Module.Basis.traceDual_traceDual] at h
    rw [h, Algebra.traceForm_apply, mul_comm]

end Trace

section Fourier

variable {K : Type*} [Field K] {n : ℕ}

/-- **Fourier transform over a finite field.** Let `v = (v_0, …, v_(n-1)) ∈ Fⁿ`. Its Fourier
transform is the word `V = (V_0, …, V_(n-1))` with `V_j = ∑_i v_i α ^ (i j)`.

In Lean: `α` is any element of any field `K`; the book's setting, `α` of order `n` in
`𝔽_(q ^ m)`, is a hypothesis of the theorems. -/
@[book "def:ffc-fourier"]
def dftBook (α : K) (v : Fin n → K) (j : Fin n) : K := ∑ i, v i * α ^ (i.val * j.val)

/-- The sums behind the inverse transform: for `α` of order `n`, the sum of
`α ^ (a j) α ^ (-(b j))` over `j` is `n` when `a = b` and `0` otherwise. -/
theorem sum_pow_mul_inv_pow_book {α : K} (hα : IsPrimitiveRoot α n) (a b : Fin n) :
    ∑ j : Fin n, α ^ (a.val * j.val) * α⁻¹ ^ (b.val * j.val) = if a = b then (n : K) else 0 := by
  have h0 : α ≠ 0 := hα.ne_zero (Fin.pos a).ne'
  have hterm : ∀ j : Fin n, α ^ (a.val * j.val) * α⁻¹ ^ (b.val * j.val) =
      (α ^ a.val * (α ^ b.val)⁻¹) ^ j.val := by
    intro j
    rw [pow_mul, pow_mul, inv_pow, mul_pow]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j => (α ^ a.val * (α ^ b.val)⁻¹) ^ j)]
  split_ifs with hab
  · subst hab
    simp [mul_inv_cancel₀ (pow_ne_zero _ h0)]
  · set β := α ^ a.val * (α ^ b.val)⁻¹ with hβ
    have hβ1 : β ≠ 1 := by
      intro h
      rw [hβ, mul_inv_eq_one₀ (pow_ne_zero _ h0)] at h
      exact hab (Fin.ext (hα.pow_inj a.isLt b.isLt h))
    have hβn : β ^ n = 1 := by
      rw [hβ, mul_pow, inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm a.val, Nat.mul_comm b.val,
        pow_mul, pow_mul, hα.pow_eq_one, one_pow, one_pow, inv_one, mul_one]
    have h := mul_geom_sum β n
    rw [hβn, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hβ1)

/-- The inverse transform `v_i = n⁻¹ ∑_j V_j α ^ (-(i j))`. -/
def invDftBook (α : K) (V : Fin n → K) (i : Fin n) : K :=
  (n : K)⁻¹ * ∑ j, V j * α⁻¹ ^ (i.val * j.val)

theorem natCast_ne_zero_book {α : K} (hα : IsPrimitiveRoot α n) (i : Fin n) : (n : K) ≠ 0 := by
  have : NeZero n := ⟨(Fin.pos i).ne'⟩
  exact (hα.neZero').out

theorem invDftBook_dftBook {α : K} (hα : IsPrimitiveRoot α n) (v : Fin n → K) :
    invDftBook α (dftBook α v) = v := by
  funext i
  have hn := natCast_ne_zero_book hα i
  unfold invDftBook dftBook
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, sum_pow_mul_inv_pow_book hα]
  simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
  field_simp

theorem dftBook_invDftBook {α : K} (hα : IsPrimitiveRoot α n) (V : Fin n → K) :
    dftBook α (invDftBook α V) = V := by
  funext k
  have hn := natCast_ne_zero_book hα k
  have key : ∀ j : Fin n, ∑ i : Fin n, α⁻¹ ^ (i.val * j.val) * α ^ (i.val * k.val) =
      if j = k then (n : K) else 0 := by
    intro j
    have h := sum_pow_mul_inv_pow_book hα k j
    have hc : (if j = k then (n : K) else 0) = if k = j then (n : K) else 0 := by
      rcases eq_or_ne j k with rfl | hjk
      · simp
      · simp [hjk, hjk.symm]
    rw [hc, ← h]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.mul_comm i.val j.val, Nat.mul_comm i.val k.val, mul_comm]
  have h2 : ∀ i : Fin n, invDftBook α V i * α ^ (i.val * k.val) =
      ∑ j, (n : K)⁻¹ * V j * (α⁻¹ ^ (i.val * j.val) * α ^ (i.val * k.val)) := by
    intro i
    rw [invDftBook, mul_sum, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  rw [dftBook, sum_congr rfl fun i _ => h2 i, sum_comm]
  simp_rw [← mul_sum, key]
  rw [sum_eq_single k (fun j _ hj => by simp [hj]) (fun h => absurd (mem_univ k) h)]
  simp only [↓reduceIte]
  rw [mul_right_comm, inv_mul_cancel₀ hn, one_mul]

/-- **The inverse transform.** For `i = 0, …, n - 1`, `v_i = (1/n) ∑_j V_j α ^ (-(i j))`. So the
transform is a bijection from `Fⁿ` to `Fⁿ`.

In Lean: `α` is a primitive `n`-th root of unity in a field `K`, and `α ^ (-(i j))` is
`α⁻¹ ^ (i j)`. -/
@[book "thm:ffc-fourier-inverse"]
theorem fourier_inverse_book {α : K} (hα : IsPrimitiveRoot α n) :
    (∀ (v : Fin n → K) (i : Fin n),
      v i = (n : K)⁻¹ * ∑ j, dftBook α v j * α⁻¹ ^ (i.val * j.val)) ∧
      Function.Bijective (dftBook α (n := n)) := by
  refine ⟨fun v i => (congrFun (invDftBook_dftBook hα v) i).symm, ?_, ?_⟩
  · exact Function.LeftInverse.injective (invDftBook_dftBook hα)
  · exact Function.RightInverse.surjective (dftBook_invDftBook hα)

/-- Horner's rule: `hornerBook x [c_0, …, c_k] = c_0 + x (c_1 + x (⋯ + x c_k))`. -/
def hornerBook (x : K) : List K → K
  | [] => 0
  | c :: cs => c + x * hornerBook x cs

theorem hornerBook_ofFn (x : K) : ∀ {m : ℕ} (v : Fin m → K),
    hornerBook x (List.ofFn v) = ∑ i, v i * x ^ i.val
  | 0, v => by simp [hornerBook]
  | m + 1, v => by
    rw [List.ofFn_succ, hornerBook, hornerBook_ofFn x, Fin.sum_univ_succ, mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    exact sum_congr rfl fun i _ => by ring

/-- **Fourier transform over a finite field, the algorithm.** Input: `v ∈ Fⁿ` and `α ∈ F` of
order `n`. For `j = 0, …, n - 1`, `V_j ← v(α ^ j)` by Horner's rule. Return `V`. -/
@[book "alg:ffc-fourier"]
def dftHornerBook (α : K) (v : Fin n → K) (j : Fin n) : K :=
  hornerBook (α ^ j.val) (List.ofFn v)

/-- The algorithm computes the transform. -/
@[book "alg:ffc-fourier"]
theorem dftHornerBook_eq (α : K) (v : Fin n → K) : dftHornerBook α v = dftBook α v := by
  funext j
  rw [dftHornerBook, hornerBook_ofFn, dftBook]
  refine sum_congr rfl fun i _ => ?_
  rw [← pow_mul, Nat.mul_comm]

/-- The cyclic convolution: `(u * v)_k` is the sum of `u_i v_l` over the pairs with
`i + l ≡ k (mod n)`. -/
def convBook (u v : Fin n → K) (k : Fin n) : K :=
  ∑ i, ∑ l, if i + l = k then u i * v l else 0

/-- **Convolution becomes a product.** Let `U`, `V` and `W` be the transforms of `u`, `v` and
`w = u * v`. Then `W_j = U_j V_j` for every `j`.

In Lean: only `α ^ n = 1` is used, not that `α` has order `n`. -/
@[book "prop:ffc-convolution"]
theorem convolution_book {α : K} (hα : α ^ n = 1) (u v : Fin n → K) (j : Fin n) :
    dftBook α (convBook u v) j = dftBook α u j * dftBook α v j := by
  unfold dftBook convBook
  have key : ∀ i l : Fin n,
      α ^ ((i + l).val * j.val) = α ^ (i.val * j.val) * α ^ (l.val * j.val) := by
    intro i l
    rw [Fin.val_add, pow_mul, ← pow_eq_pow_mod _ hα, ← pow_mul, ← pow_add, add_mul]
  rw [sum_mul_sum]
  simp_rw [sum_mul, ite_mul, zero_mul]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_ite_eq]
  simp only [mem_univ, ↓reduceIte]
  rw [key]
  ring

/-- An element `x` of an extension of a field `F` with `q` elements lies in `F` when
`x ^ q = x`. -/
theorem mem_range_algebraMap_of_pow_card_book {F : Type*} [Field F] [Fintype F] [Algebra F K]
    {x : K} (hx : x ^ Fintype.card F = x) : x ∈ Set.range (algebraMap F K) := by
  classical
  by_contra hmem
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  set P : K[X] := X ^ Fintype.card F - X with hP
  have hP0 : P ≠ 0 := X_pow_sub_X_ne_zero hq
  have hdeg : P.natDegree = Fintype.card F := natDegree_X_pow_sub_X hq
  have hroot : ∀ y : K, y ^ Fintype.card F = y → y ∈ P.roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, mem_roots hP0]
    simp [hP, hy]
  have hS : insert x (univ.image (algebraMap F K)) ⊆ P.roots.toFinset := by
    intro y hy
    rcases mem_insert.1 hy with rfl | hy
    · exact hroot _ hx
    · obtain ⟨z, -, rfl⟩ := mem_image.1 hy
      exact hroot _ (by rw [← map_pow, FiniteField.pow_card])
  have hcard : (insert x (univ.image (algebraMap F K))).card = Fintype.card F + 1 := by
    rw [card_insert_of_notMem, card_image_of_injective _ (algebraMap F K).injective, card_univ]
    intro hx'
    obtain ⟨z, -, rfl⟩ := mem_image.1 hx'
    exact hmem ⟨z, rfl⟩
  have := (card_le_card hS).trans ((Multiset.toFinset_card_le _).trans (card_roots' P))
  omega

/-- **Conjugate values.** Let `V` be the transform of `v ∈ Fⁿ`. All letters of `v` lie in `𝔽_q`
exactly when `V_(q j) = V_j ^ q` for every `j`, with indices modulo `n`.

In Lean: `𝔽_q` is a finite field `F` with `q` elements, `K` is a field that is an algebra over
`F` (the book's `F`), and `α ∈ K` is a primitive `n`-th root of unity. A letter lies in `𝔽_q`
when it is in the image of `algebraMap F K`. The index `q j` modulo `n` is the `k` with
`k = q j mod n`. -/
@[book "prop:ffc-conjugate-spectrum"]
theorem conjugate_spectrum_book {F : Type*} [Field F] [Fintype F] [Algebra F K] {α : K}
    (hα : IsPrimitiveRoot α n) (v : Fin n → K) :
    (∀ i, v i ∈ Set.range (algebraMap F K)) ↔
      ∀ j k : Fin n, k.val = Fintype.card F * j.val % n →
        dftBook α v k = dftBook α v j ^ Fintype.card F := by
  set q := Fintype.card F with hqdef
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · exact ⟨fun _ j => j.elim0, fun _ i => i.elim0⟩
  have hfrob : ∀ x : K, FiniteField.frobeniusAlgHom F K x = x ^ q := fun x => rfl
  have step : ∀ j k : Fin n, k.val = q * j.val % n →
      dftBook α v j ^ q = dftBook α (fun i => v i ^ q) k := by
    intro j k hk
    rw [← hfrob, dftBook, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, hfrob, hfrob, ← pow_mul,
      show q * (i.val * j.val) = q * j.val * i.val by ring, pow_mul,
      pow_eq_pow_mod (q * j.val) hα.pow_eq_one, ← hk, ← pow_mul, Nat.mul_comm]
  constructor
  · intro h j k hk
    have hv : (fun i => v i ^ q) = v := by
      funext i
      obtain ⟨y, hy⟩ := h i
      rw [← hy, ← map_pow, FiniteField.pow_card]
    rw [step j k hk, hv]
  · intro h
    have hprim : IsPrimitiveRoot (α ^ q) n :=
      hα.map_of_injective (f := FiniteField.frobeniusAlgHom F K) (RingHom.injective _)
    have hcop : Nat.Coprime q n := (hα.pow_iff_coprime hnpos q).1 hprim
    have hsurj : Function.Surjective
        (fun j : Fin n => (⟨q * j.val % n, Nat.mod_lt _ hnpos⟩ : Fin n)) := by
      apply Finite.surjective_of_injective
      intro a b hab
      have h' : q * a.val % n = q * b.val % n := congrArg Fin.val hab
      have hmod : a.val ≡ b.val [MOD n] := Nat.ModEq.cancel_left_of_coprime hcop.symm h'
      exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod)
    have hv : (fun i => v i ^ q) = v := by
      apply (fourier_inverse_book hα).2.1
      funext k
      obtain ⟨j, hj⟩ := hsurj k
      have hk : k.val = q * j.val % n := by rw [← hj]
      rw [← step j k hk, h j k hk]
    exact fun i => mem_range_algebraMap_of_pow_card_book (congrFun hv i)

end Fourier

section Euclid

variable {F : Type*} [Field F]

/-- **Division and Euclid's algorithm, the division.** The quotient `Q` and the remainder `r` of
the division of `a` by `b`.

In Lean: these are `a / b` and `a % b` of Mathlib, which are the unique `Q` and `r` with
`a = Q b + r` and `deg r < deg b`; the loop that removes one leading term at each step is not
written out. -/
@[book "alg:ffc-poly"]
noncomputable def polyDivBook (a b : F[X]) : F[X] × F[X] := (a / b, a % b)

/-- The division gives `a = Q b + r` with `deg r < deg b`. -/
@[book "alg:ffc-poly"]
theorem polyDivBook_spec (a b : F[X]) (hb : b ≠ 0) :
    a = (polyDivBook a b).1 * b + (polyDivBook a b).2 ∧
      (polyDivBook a b).2.degree < b.degree := by
  refine ⟨?_, EuclideanDomain.mod_lt a hb⟩
  simp only [polyDivBook]
  rw [mul_comm]
  exact (EuclideanDomain.div_add_mod a b).symm

open Classical in
/-- The rows of Euclid's algorithm from the rows `(r₀, s₀, t₀)` and `(r₁, s₁, t₁)`. -/
noncomputable def euclidRowsAuxBook (r₀ s₀ t₀ r₁ s₁ t₁ : F[X]) : List (F[X] × F[X] × F[X]) :=
  if r₁ = 0 then [(r₀, s₀, t₀), (r₁, s₁, t₁)] else
    (r₀, s₀, t₀) :: euclidRowsAuxBook r₁ s₁ t₁ (r₀ % r₁) (s₀ - r₀ / r₁ * s₁) (t₀ - r₀ / r₁ * t₁)
termination_by if r₁ = 0 then 0 else r₁.natDegree + 1
decreasing_by
  split_ifs
  all_goals first
    | omega
    | (have := natDegree_lt_natDegree ‹¬r₀ % r₁ = 0› (EuclideanDomain.mod_lt r₀ ‹¬r₁ = 0›)
       omega)

/-- **Division and Euclid's algorithm, Euclid.** Write the rows `(a, 1, 0)` and `(b, 0, 1)`.
While the last row `(r, s, t)` has `r ≠ 0`, divide the `r` before it by `r`, and append the row
before it minus `Q` times the last row. Return the rows. -/
@[book "alg:ffc-poly"]
noncomputable def euclidRowsBook (a b : F[X]) : List (F[X] × F[X] × F[X]) :=
  euclidRowsAuxBook a 1 0 b 0 1

open Classical in
theorem euclidRowsAuxBook_spec (a b : F[X]) (r₀ s₀ t₀ r₁ s₁ t₁ : F[X])
    (h₀ : r₀ = s₀ * a + t₀ * b) (h₁ : r₁ = s₁ * a + t₁ * b) :
    (∀ x ∈ euclidRowsAuxBook r₀ s₀ t₀ r₁ s₁ t₁, x.1 = x.2.1 * a + x.2.2 * b) ∧
      ∃ (pre : List (F[X] × F[X] × F[X])) (r s t s' t' : F[X]),
        euclidRowsAuxBook r₀ s₀ t₀ r₁ s₁ t₁ = pre ++ [(r, s, t), (0, s', t')] ∧
          ∀ d, d ∣ r ↔ d ∣ r₀ ∧ d ∣ r₁ := by
  rw [euclidRowsAuxBook]
  split_ifs with h
  · subst h
    refine ⟨?_, [], r₀, s₀, t₀, s₁, t₁, rfl, fun d => by simp⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [h₀, h₁]
  · have h₂ : r₀ % r₁ = (s₀ - r₀ / r₁ * s₁) * a + (t₀ - r₀ / r₁ * t₁) * b := by
      have e := EuclideanDomain.div_add_mod r₀ r₁
      linear_combination e + h₀ - (r₀ / r₁) * h₁
    obtain ⟨hall, pre, r, s, t, s', t', heq, hd⟩ :=
      euclidRowsAuxBook_spec a b r₁ s₁ t₁ _ _ _ h₁ h₂
    refine ⟨?_, (r₀, s₀, t₀) :: pre, r, s, t, s', t', by rw [heq]; rfl, fun d => ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [h₀, hall x hx]
    · rw [hd d]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1⟩
        rw [← EuclideanDomain.div_add_mod r₀ r₁]
        exact dvd_add (dvd_mul_of_dvd_left h1 _) h2
      · rintro ⟨h1, h2⟩
        refine ⟨h2, ?_⟩
        rw [EuclideanDomain.mod_eq_sub_mul_div]
        exact dvd_sub h1 (dvd_mul_of_dvd_left h2 _)
termination_by if r₁ = 0 then 0 else r₁.natDegree + 1
decreasing_by
  split_ifs
  all_goals first
    | omega
    | (have := natDegree_lt_natDegree ‹¬r₀ % r₁ = 0› (EuclideanDomain.mod_lt r₀ ‹¬r₁ = 0›)
       omega)

/-- Euclid's algorithm is correct: every row `(r, s, t)` has `r = s a + t b`, the last row has
`r = 0`, and the `r` of the row before it is a greatest common divisor of `a` and `b`. -/
@[book "alg:ffc-poly"]
theorem euclidRowsBook_spec (a b : F[X]) :
    (∀ x ∈ euclidRowsBook a b, x.1 = x.2.1 * a + x.2.2 * b) ∧
      ∃ (pre : List (F[X] × F[X] × F[X])) (r s t s' t' : F[X]),
        euclidRowsBook a b = pre ++ [(r, s, t), (0, s', t')] ∧
          r ∣ a ∧ r ∣ b ∧ ∀ d, d ∣ a → d ∣ b → d ∣ r := by
  obtain ⟨hall, pre, r, s, t, s', t', heq, hd⟩ :=
    euclidRowsAuxBook_spec a b a 1 0 b 0 1 (by ring) (by ring)
  refine ⟨hall, pre, r, s, t, s', t', heq, ((hd r).1 dvd_rfl).1, ((hd r).1 dvd_rfl).2,
    fun d ha hb => (hd d).2 ⟨ha, hb⟩⟩

end Euclid

section Chien

variable {K : Type*} [Field K] [DecidableEq K] {d : ℕ}

/-- One step of the Chien search: `w_i ← w_i g ^ i`. -/
def chienStepBook (g : K) (w : Fin d → K) : Fin d → K := fun i => w i * g ^ i.val

/-- The loop of the Chien search, from step `k`, for `m` more steps. -/
def chienLoopBook (g : K) : ℕ → ℕ → (Fin d → K) → List K
  | _, 0, _ => []
  | k, m + 1, w =>
    (if ∑ i, w i = 0 then [g ^ k] else []) ++ chienLoopBook g (k + 1) m (chienStepBook g w)

/-- **Chien search.** Input: `f = f_0 + f_1 x + ⋯ + f_d x ^ d ≠ 0` over `𝔽_q` and a generator
`g` of `𝔽_qˣ`. Set `w_i ← f_i`. For `k = 0, …, q - 2`: if `w_0 + ⋯ + w_d = 0`, output the root
`g ^ k`; then `w_i ← w_i g ^ i`.

In Lean: `f` is given by its list of coefficients, a function on `Fin d`, and `q` is a
parameter. -/
@[book "alg:ffc-roots"]
def chienBook (f : Fin d → K) (g : K) (q : ℕ) : List K := chienLoopBook g 0 (q - 1) f

theorem mem_chienLoopBook (g : K) (f : Fin d → K) (x : K) : ∀ m k : ℕ,
    x ∈ chienLoopBook g k m (fun i => f i * g ^ (i.val * k)) ↔
      ∃ j, k ≤ j ∧ j < k + m ∧ x = g ^ j ∧ ∑ i, f i * (g ^ j) ^ i.val = 0 := by
  intro m
  induction m with
  | zero =>
    intro k
    simp only [chienLoopBook, List.not_mem_nil, false_iff, not_exists, not_and]
    intro j h1 h2
    omega
  | succ m ih =>
    intro k
    have hstep : chienStepBook g (fun i : Fin d => f i * g ^ (i.val * k)) =
        fun i => f i * g ^ (i.val * (k + 1)) := by
      funext i
      simp only [chienStepBook]
      rw [mul_assoc, ← pow_add, Nat.mul_succ]
    have hsum : ∑ i : Fin d, f i * g ^ (i.val * k) = ∑ i, f i * (g ^ k) ^ i.val :=
      sum_congr rfl fun i _ => by rw [← pow_mul, Nat.mul_comm]
    rw [chienLoopBook, List.mem_append, hstep, ih (k + 1), hsum]
    constructor
    · rintro (h | ⟨j, h1, h2, h3, h4⟩)
      · split_ifs at h with hz
        · exact ⟨k, le_rfl, by omega, List.mem_singleton.1 h, hz⟩
        · simp at h
      · exact ⟨j, by omega, by omega, h3, h4⟩
    · rintro ⟨j, h1, h2, rfl, h4⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · left
        simp only [h4, ↓reduceIte]
        exact List.mem_singleton_self _
      · right
        exact ⟨j, hlt, by omega, rfl, h4⟩

/-- The Chien search finds the nonzero roots: if `g` generates `Kˣ`, the output is the list of
the `x ≠ 0` with `f_0 + f_1 x + ⋯ = 0`. -/
theorem mem_chienBook [Fintype K] {g : K} (hg : orderOf g = Fintype.card K - 1)
    (f : Fin d → K) (x : K) :
    x ∈ chienBook f g (Fintype.card K) ↔ x ≠ 0 ∧ ∑ i, f i * x ^ i.val = 0 := by
  have h0 : (fun i : Fin d => f i * g ^ (i.val * 0)) = f := by
    funext i
    simp
  have h := mem_chienLoopBook g f x (Fintype.card K - 1) 0
  rw [h0] at h
  rw [chienBook, h]
  have hg0 := ne_zero_of_orderOf_book hg
  constructor
  · rintro ⟨j, -, -, rfl, hj⟩
    exact ⟨pow_ne_zero _ hg0, hj⟩
  · rintro ⟨hx, hfx⟩
    obtain ⟨j, hj, rfl⟩ := exists_pow_eq_of_orderOf_book hg hx
    exact ⟨j, Nat.zero_le _, by omega, rfl, hfx⟩

/-- The Chien search on the coefficients `f_0, …, f_d` of a polynomial `f` with a generator `g`
returns the nonzero roots of `f`. -/
@[book "alg:ffc-roots"]
theorem mem_chienBook_coeff [Fintype K] {g : K} (hg : orderOf g = Fintype.card K - 1)
    (p : K[X]) (x : K) :
    x ∈ chienBook (fun i : Fin (p.natDegree + 1) => p.coeff i) g (Fintype.card K) ↔
      x ≠ 0 ∧ p.IsRoot x := by
  rw [mem_chienBook hg, IsRoot.def, eval_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range (fun i => p.coeff i * x ^ i)]

end Chien

section PrimitiveTest

universe u

variable {F : Type u} [Field F] [Fintype F]

theorem minpoly_dvd_X_pow_sub_one_book {F K : Type*} [Field F] [Field K] [Algebra F K] (g : K)
    (k : ℕ) : minpoly F g ∣ X ^ k - 1 ↔ g ^ k = 1 := by
  rw [minpoly.dvd_iff, map_sub, map_pow, aeval_X, map_one, sub_eq_zero]

/-- If `minpoly F g` is primitive in the sense of the book, then `K` has `q ^ m` elements, where
`m` is the degree of `minpoly F g`. -/
theorem card_eq_pow_natDegree_minpoly_book {K : Type*} [Field K] [Fintype K] [Algebra F K] {g : K}
    (hg : orderOf g = Fintype.card K - 1) :
    Fintype.card K = Fintype.card F ^ (minpoly F g).natDegree := by
  have : FiniteDimensional F K := Module.Finite.of_finite
  have htop : IntermediateField.adjoin F {g} = ⊤ := by
    rw [eq_top_iff]
    intro a _
    by_cases ha : a = 0
    · rw [ha]
      exact zero_mem _
    · obtain ⟨i, -, hi⟩ := exists_pow_eq_of_orderOf_book hg ha
      rw [← hi]
      exact pow_mem (IntermediateField.mem_adjoin_simple_self F g) i
  have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := F) g)
  rw [htop, IntermediateField.finrank_top'] at h1
  rw [← h1]
  exact Module.card_eq_pow_finrank

/-- **A test for primitive polynomials.** Let `f ∈ 𝔽_q[x]` be monic of degree `m ≥ 1`, and let
`N = q ^ m - 1`. Then `f` is primitive exactly when
1. `x ^ N ≡ 1 (mod f)`, and
2. `x ^ (N / ℓ) ≢ 1 (mod f)` for every prime `ℓ` that divides `N`.

In Lean: `x ^ k ≡ 1 (mod f)` is the statement that `f` divides `x ^ k - 1`. -/
@[book "prop:ffc-primitive-test"]
theorem primitive_test_book {f : F[X]} (hf : f.Monic) (hm : 1 ≤ f.natDegree) :
    IsPrimitivePolyBook f ↔
      f ∣ X ^ (Fintype.card F ^ f.natDegree - 1) - 1 ∧
        ∀ l : ℕ, l.Prime → l ∣ Fintype.card F ^ f.natDegree - 1 →
          ¬ f ∣ X ^ ((Fintype.card F ^ f.natDegree - 1) / l) - 1 := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hN : 0 < Fintype.card F ^ f.natDegree - 1 := by
    have := Nat.one_lt_pow (by omega : f.natDegree ≠ 0) hq
    omega
  constructor
  · rintro ⟨K, _, _, _, g, hg, rfl⟩
    have hcard := card_eq_pow_natDegree_minpoly_book (F := F) hg
    rw [← hcard, ← hg] at hN ⊢
    simp only [minpoly_dvd_X_pow_sub_one_book]
    refine ⟨pow_orderOf_eq_one g, fun l hl hdvd h => ?_⟩
    have h1 := orderOf_dvd_of_pow_eq_one h
    have h2 : orderOf g / l < orderOf g := Nat.div_lt_self hN hl.one_lt
    have h3 : 0 < orderOf g / l := Nat.div_pos (Nat.le_of_dvd hN hdvd) hl.pos
    exact absurd (Nat.le_of_dvd h3 h1) (by omega)
  · rintro ⟨h1, h2⟩
    have hroot : ∀ k, f ∣ X ^ k - 1 ↔ AdjoinRoot.root f ^ k = 1 := by
      intro k
      rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero]
    have : Nontrivial (AdjoinRoot f) :=
      AdjoinRoot.nontrivial f (by rw [degree_eq_natDegree hf.ne_zero]; exact_mod_cast (by omega))
    have hfin : Module.Finite F (AdjoinRoot f) := (AdjoinRoot.powerBasis' hf).finite
    have : Finite (AdjoinRoot f) := Module.finite_of_finite F
    let := Fintype.ofFinite (AdjoinRoot f)
    have hcard : Fintype.card (AdjoinRoot f) = Fintype.card F ^ f.natDegree := by
      rw [Module.card_eq_pow_finrank (K := F), (AdjoinRoot.powerBasis' hf).finrank,
        AdjoinRoot.powerBasis'_dim]
    have hord : orderOf (AdjoinRoot.root f) = Fintype.card F ^ f.natDegree - 1 :=
      orderOf_eq_of_pow_and_pow_div_prime ((hroot _).1 h1)
        fun p hp hd h => h2 p hp hd ((hroot _).2 h)
    have hunit : IsUnit (AdjoinRoot.root f) := IsUnit.of_pow_eq_one ((hroot _).1 h1) hN.ne'
    have hsurj : ∀ a : AdjoinRoot f, a ≠ 0 → ∃ i, AdjoinRoot.root f ^ i = a := by
      classical
      have himg : (range (orderOf (AdjoinRoot.root f))).image (AdjoinRoot.root f ^ ·) =
          univ.erase 0 := by
        apply eq_of_subset_of_card_le
        · intro a ha
          obtain ⟨i, -, rfl⟩ := mem_image.1 ha
          exact mem_erase.2 ⟨(hunit.pow i).ne_zero, mem_univ _⟩
        · rw [card_erase_of_mem (mem_univ _), card_univ, hcard,
            card_image_of_injOn, card_range, hord]
          intro i hi j hj hij
          exact pow_injOn_Iio_orderOf (by simpa using hi) (by simpa using hj) hij
      intro a ha
      have : a ∈ (range (orderOf (AdjoinRoot.root f))).image (AdjoinRoot.root f ^ ·) := by
        rw [himg]
        exact mem_erase.2 ⟨ha, mem_univ _⟩
      obtain ⟨i, -, hi⟩ := mem_image.1 this
      exact ⟨i, hi⟩
    have hdom : IsDomain (AdjoinRoot f) := by
      have : NoZeroDivisors (AdjoinRoot f) := ⟨fun {a b} hab => by
        by_contra! h
        obtain ⟨i, rfl⟩ := hsurj a h.1
        exact h.2 ((hunit.pow i).mul_right_eq_zero.1 hab)⟩
      exact NoZeroDivisors.to_isDomain _
    have hirr : Irreducible f :=
      ((Ideal.span_singleton_prime hf.ne_zero).1
        ((Ideal.Quotient.isDomain_iff_prime _).1 hdom)).irreducible
    have : Fact (Irreducible f) := ⟨hirr⟩
    refine ⟨AdjoinRoot f, inferInstance, inferInstance, inferInstance, AdjoinRoot.root f, ?_, ?_⟩
    · rw [hord, hcard]
    · rw [AdjoinRoot.minpoly_root hf.ne_zero, hf.leadingCoeff, inv_one, C_1, mul_one]

/-- **The number of primitive polynomials.** There are `φ(q ^ m - 1) / m` primitive polynomials
of degree `m` over `𝔽_q`.

In Lean: `m ≥ 1`, and the second part says that the division is exact. -/
@[book "thm:ffc-primitive-count"]
theorem primitive_count_book {m : ℕ} (hm : 1 ≤ m) :
    {f : F[X] | IsPrimitivePolyBook f ∧ f.natDegree = m}.ncard =
        (Fintype.card F ^ m - 1).totient / m ∧
      m ∣ (Fintype.card F ^ m - 1).totient := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists F
  have hpp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨s, -, hs⟩ := FiniteField.card F p
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hqm : 1 < Fintype.card F ^ m := Nat.one_lt_pow (by omega) hq
  set N := Fintype.card F ^ m - 1 with hNdef
  have hN : 0 < N := by omega
  have hcop1 : Nat.Coprime (Fintype.card F) N := by
    have h1 : Nat.Coprime (Fintype.card F ^ m) N := by
      rw [show Fintype.card F ^ m = N + 1 by omega]
      exact (Nat.coprime_self_add_left.2 (Nat.coprime_one_left N))
    exact Nat.Coprime.coprime_dvd_left (dvd_pow_self _ (by omega)) h1
  have hcop : p.Coprime N := by
    refine Nat.Coprime.coprime_dvd_left ?_ hcop1
    rw [hs]
    exact dvd_pow_self p s.pos.ne'
  -- the order of `q` modulo `N` is `m`
  have hord : orderOf (ZMod.unitOfCoprime _ (hcop.pow_left s)) = m := by
    have key : ∀ j, ZMod.unitOfCoprime _ (hcop.pow_left s) ^ j = 1 ↔
        N ∣ Fintype.card F ^ j - 1 := by
      intro j
      rw [← Units.val_inj, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one, ← hs,
        ← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), sub_eq_zero]
      push_cast
      rfl
    rw [orderOf_eq_iff (by omega)]
    refine ⟨(key m).2 dvd_rfl, fun j hj hj0 h => ?_⟩
    have h1 := (key j).1 h
    have h2 : 1 < Fintype.card F ^ j := Nat.one_lt_pow (by omega) hq
    have h3 : Fintype.card F ^ j < Fintype.card F ^ m := Nat.pow_lt_pow_right hq hj
    exact absurd (Nat.le_of_dvd (by omega) h1) (by omega)
  have hNF : NeZero ((N : ℕ) : F) := ⟨by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact fun h => (hpp.out.coprime_iff_not_dvd.1 hcop) h⟩
  have hset : {f : F[X] | IsPrimitivePolyBook f ∧ f.natDegree = m} =
      ((UniqueFactorizationMonoid.normalizedFactors (cyclotomic N F)).toFinset : Set F[X]) := by
    ext f
    rw [Set.mem_ofPred_eq, mem_coe, Multiset.mem_toFinset,
      UniqueFactorizationMonoid.mem_normalizedFactors_iff' (cyclotomic_ne_zero N F)]
    constructor
    · rintro ⟨⟨K, _, _, _, g, hg, rfl⟩, hdeg⟩
      have hcard := card_eq_pow_natDegree_minpoly_book (F := F) hg
      rw [hdeg] at hcard
      have hint : IsIntegral F g := Algebra.IsIntegral.isIntegral g
      have hprim : IsPrimitiveRoot g N := by
        rw [hNdef, ← hcard, ← hg]
        exact IsPrimitiveRoot.orderOf g
      refine ⟨minpoly.irreducible hint, (minpoly.monic hint).normalize_eq_self, ?_⟩
      rw [minpoly.dvd_iff, aeval_def, ← eval_map, map_cyclotomic]
      exact hprim.isRoot_cyclotomic hN
    · rintro ⟨hirr, hnorm, hdvd⟩
      have hmon : f.Monic := by
        rw [← hnorm]
        exact monic_normalize hirr.ne_zero
      have hdeg : f.natDegree = m := by
        rw [natDegree_of_dvd_cyclotomic_of_irreducible hs hcop hdvd hirr, hord]
      refine ⟨?_, hdeg⟩
      have : Fact (Irreducible f) := ⟨hirr⟩
      have hfin : Module.Finite F (AdjoinRoot f) := (AdjoinRoot.powerBasis' hmon).finite
      have : Finite (AdjoinRoot f) := Module.finite_of_finite F
      let := Fintype.ofFinite (AdjoinRoot f)
      have hcard : Fintype.card (AdjoinRoot f) = Fintype.card F ^ f.natDegree := by
        rw [Module.card_eq_pow_finrank (K := F), (AdjoinRoot.powerBasis' hmon).finrank,
          AdjoinRoot.powerBasis'_dim]
      have hmin : minpoly F (AdjoinRoot.root f) = f := by
        rw [AdjoinRoot.minpoly_root hmon.ne_zero, hmon.leadingCoeff, inv_one, C_1, mul_one]
      refine ⟨AdjoinRoot f, inferInstance, inferInstance, inferInstance, AdjoinRoot.root f, ?_,
        hmin⟩
      have hNK : NeZero ((N : ℕ) : AdjoinRoot f) := ⟨by
        rw [← map_natCast (algebraMap F (AdjoinRoot f)), Ne,
          map_eq_zero_iff _ (algebraMap F (AdjoinRoot f)).injective]
        exact hNF.out⟩
      have hr : IsRoot (cyclotomic N (AdjoinRoot f)) (AdjoinRoot.root f) := by
        rw [← map_cyclotomic N (algebraMap F (AdjoinRoot f)), IsRoot.def, eval_map, ← aeval_def,
          ← minpoly.dvd_iff, hmin]
        exact hdvd
      rw [hcard, hdeg, ← hNdef]
      exact (isRoot_cyclotomic_iff.1 hr).eq_orderOf.symm
  have hcount := normalizedFactors_cyclotomic_card hs hcop
  rw [hord] at hcount
  refine ⟨by rw [hset, Set.ncard_coe_finset, hcount], ?_⟩
  have : NeZero N := ⟨hN.ne'⟩
  have h := ZMod.card_units_eq_totient N
  rw [← h, ← hord]
  exact orderOf_dvd_card

end PrimitiveTest

end Math3.D5
