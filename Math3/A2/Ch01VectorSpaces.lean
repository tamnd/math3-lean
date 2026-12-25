/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Algebra.RestrictScalars
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finsupp.Encodable
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Order.Zorn
import Math3.Core

/-!
# A2 Chapter 1: vector spaces over a field

This module states and proves the results of Chapter 1 of the volume A2.

* The field `ℤ/nℤ`, the inverse modulo `n` by the extended Euclidean algorithm, the
  characteristic of a field and the prime field.
* Independent families and bases, chains and Zorn's lemma, the existence of bases and the
  invariance of dimension, and two spaces with no countable basis.
* The space of linear maps, the free property of a basis and the dimension of `Hom(V, W)`.
* Restriction of scalars, the degree of an extension, the tower law and the size of a finite
  field.

The algorithm for the reduced row echelon form and the count of the subspaces of `F^n` over a
finite field are not stated here.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A2

open Module Cardinal

/-! ### Fields -/

/-- The set `ℤ/nℤ` is a field exactly when `n` is a prime.

In Lean: `n ≥ 2`, and "is a field" is `IsField (ZMod n)`. -/
@[book "thm:fld-fp-field"]
theorem zmod_isField_iff {n : ℕ} (hn : 2 ≤ n) : IsField (ZMod n) ↔ n.Prime := by
  constructor
  · intro h
    have : IsDomain (ZMod n) := h.isDomain
    rcases CharP.char_is_prime_or_zero (ZMod n) n with hp | h0
    · exact hp
    · omega
  · intro hp
    have := Fact.mk hp
    exact Field.toIsField (ZMod n)

/-- The loop of the inverse modulo `n`. While `r₁ ≠ 0`, with `q` the quotient of `r₀` by `r₁`,
the pair `(r₀, r₁)` becomes `(r₁, r₀ - q r₁)` and `(s₀, s₁)` becomes `(s₁, s₀ - q s₁)`; then the
loop returns `(r₀, s₀)`. -/
@[book "alg:fld-inverse-mod-p"]
def fldInvLoop (r₀ r₁ : ℕ) (s₀ s₁ : ℤ) : ℕ × ℤ :=
  if r₁ = 0 then (r₀, s₀) else fldInvLoop r₁ (r₀ % r₁) s₁ (s₀ - (r₀ / r₁ : ℕ) * s₁)
termination_by r₁
decreasing_by exact Nat.mod_lt r₀ (by omega)

/-- The inverse of `a` modulo `n`: start the loop at `(r₀, r₁) = (n, a)` and
`(s₀, s₁) = (0, 1)`. If `r₀ ≠ 1` at the end, there is no inverse; else the answer is `s₀ mod n`. -/
@[book "alg:fld-inverse-mod-p"]
def fldInvMod (n a : ℕ) : Option ℕ :=
  if (fldInvLoop n a 0 1).1 = 1 then some ((fldInvLoop n a 0 1).2 % n).toNat else none

/-- The loop keeps `s₀ a ≡ r₀` and `s₁ a ≡ r₁` modulo `n`, and it returns `gcd(r₀, r₁)`. -/
theorem fldInvLoop_spec (n a r₁ : ℕ) :
    ∀ (r₀ : ℕ) (s₀ s₁ : ℤ), (n : ℤ) ∣ s₀ * a - r₀ → (n : ℤ) ∣ s₁ * a - r₁ →
      (fldInvLoop r₀ r₁ s₀ s₁).1 = Nat.gcd r₀ r₁ ∧
      (n : ℤ) ∣ (fldInvLoop r₀ r₁ s₀ s₁).2 * a - (fldInvLoop r₀ r₁ s₀ s₁).1 := by
  induction r₁ using Nat.strong_induction_on with
  | _ r₁ ih =>
    intro r₀ s₀ s₁ h₀ h₁
    rw [fldInvLoop]
    split_ifs with h
    · subst h
      exact ⟨(Nat.gcd_zero_right r₀).symm, h₀⟩
    · have hlt := Nat.mod_lt r₀ (Nat.pos_of_ne_zero h)
      have h3 : ((r₀ % r₁ : ℕ) : ℤ) + (r₀ / r₁ : ℕ) * r₁ = r₀ := by
        exact_mod_cast Nat.mod_add_div' r₀ r₁
      have h₂ : (n : ℤ) ∣ (s₀ - (r₀ / r₁ : ℕ) * s₁) * a - (r₀ % r₁ : ℕ) := by
        have e : (s₀ - (r₀ / r₁ : ℕ) * s₁) * a - (r₀ % r₁ : ℕ) =
            (s₀ * a - r₀) - (r₀ / r₁ : ℕ) * (s₁ * a - r₁) := by
          linear_combination (-1 : ℤ) * h3
        rw [e]
        exact dvd_sub h₀ (dvd_mul_of_dvd_right h₁ _)
      obtain ⟨g1, g2⟩ := ih (r₀ % r₁) hlt r₁ s₁ _ h₁ h₂
      refine ⟨?_, g2⟩
      rw [g1, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

/-- The algorithm is correct: an answer `b` is less than `n` with `a b = 1` in `ℤ/nℤ`, and the
algorithm reports no inverse exactly when `a` has no inverse in `ℤ/nℤ`. -/
theorem fldInvMod_spec {n : ℕ} (hn : 2 ≤ n) (a : ℕ) :
    (∀ b, fldInvMod n a = some b → b < n ∧ (a : ZMod n) * b = 1) ∧
      (fldInvMod n a = none ↔ ¬IsUnit (a : ZMod n)) := by
  obtain ⟨g1, g2⟩ := fldInvLoop_spec n a a n 0 1 (by simp) (by simp)
  constructor
  · intro b hb
    rw [fldInvMod] at hb
    split_ifs at hb with h
    obtain rfl := Option.some.inj hb
    generalize fldInvLoop n a 0 1 = L at h g2 ⊢
    rw [h, Nat.cast_one] at g2
    have hn0 : (0 : ℤ) < n := by exact_mod_cast (by omega : 0 < n)
    have hs0 : 0 ≤ L.2 % n := Int.emod_nonneg _ hn0.ne'
    have hsn : L.2 % n < n := Int.emod_lt_of_pos _ hn0
    have hcast : (((L.2 % n).toNat : ℕ) : ZMod n) = (L.2 : ZMod n) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hs0, ZMod.intCast_mod]
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).2 g2
    push_cast at hz
    refine ⟨by omega, ?_⟩
    rw [hcast, mul_comm]
    exact sub_eq_zero.1 hz
  · have hunit : IsUnit (a : ZMod n) ↔ Nat.gcd n a = 1 := by
      rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm]
    rw [hunit, ← g1, fldInvMod]
    split_ifs with h <;> simp [h]

/-- The characteristic `char F` of a field `F` is the least positive integer `m` with
`m · 1 = 0`. If no such `m` exists, the characteristic is 0.

In Lean: the characteristic is Mathlib's `ringChar F`; `fld_characteristic` shows that it is
this least `m`, or `0` when there is none. -/
@[book "def:fld-characteristic"]
noncomputable abbrev fldChar (F : Type*) [Field F] : ℕ :=
  ringChar F

/-- The characteristic `ringChar F` is the least positive `m` with `m · 1 = 0`, or `0` when
there is none. -/
theorem fld_characteristic (F : Type*) [Field F] :
    (0 < ringChar F → IsLeast {m : ℕ | 0 < m ∧ (m : F) = 0} (ringChar F)) ∧
      (ringChar F = 0 ↔ ∀ m : ℕ, 0 < m → (m : F) ≠ 0) := by
  refine ⟨fun h => ⟨⟨h, ringChar.Nat.cast_ringChar⟩, fun m hm => ?_⟩, ⟨fun h m hm hm0 => ?_, ?_⟩⟩
  · exact Nat.le_of_dvd hm.1 ((ringChar.spec F m).1 hm.2)
  · rw [ringChar.spec, h, zero_dvd_iff] at hm0
    omega
  · intro h
    by_contra h0
    exact h _ (Nat.pos_of_ne_zero h0) ringChar.Nat.cast_ringChar

/-- The characteristic of a field is 0 or a prime. If `char F = p > 0`, then `p · a = 0` for
each `a` in `F`. -/
@[book "prop:fld-char-prime"]
theorem fld_char_prime (F : Type*) [Field F] :
    (ringChar F = 0 ∨ (ringChar F).Prime) ∧ ∀ a : F, ringChar F • a = 0 := by
  refine ⟨?_, fun a => by rw [nsmul_eq_mul, ringChar.Nat.cast_ringChar, zero_mul]⟩
  rcases CharP.char_is_prime_or_zero F (ringChar F) with h | h
  · exact Or.inr h
  · exact Or.inl h

/-- The prime field of a field `F` is the set of the quotients `(m · 1)(k · 1)⁻¹` with integers
`m`, `k` and `k · 1 ≠ 0`. It is the smallest subfield of `F`.

In Lean: the prime field is the least subfield `⊥ : Subfield F`; `fld_prime_field` gives its
elements.

Partial: That the prime field is a copy of `𝔽_p` or of `ℚ` is left out. -/
@[book "def:fld-prime-field"]
abbrev fldPrimeField (F : Type*) [Field F] : Subfield F :=
  ⊥

/-- The elements of the least subfield are the quotients `m / k` of integers with `k ≠ 0`
in `F`. -/
theorem fld_prime_field (F : Type*) [Field F] (x : F) :
    x ∈ (⊥ : Subfield F) ↔ ∃ m k : ℤ, (k : F) ≠ 0 ∧ x = m / k := by
  constructor
  · intro hx
    rw [← Subfield.closure_empty, Subfield.mem_closure_iff] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    rw [Subring.closure_empty, Subring.mem_bot] at hy hz
    obtain ⟨m, rfl⟩ := hy
    obtain ⟨k, rfl⟩ := hz
    by_cases hk : (k : F) = 0
    · exact ⟨0, 1, by simp, by simp [hk]⟩
    · exact ⟨m, k, hk, rfl⟩
  · rintro ⟨m, k, -, rfl⟩
    exact div_mem (intCast_mem _ m) (intCast_mem _ k)

/-! ### Families and bases -/

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- A family `(v_i)` in `V` is an independent family when the only family `(c_i)` of finite
support with `∑ c_i v_i = 0` is the zero family. -/
@[book "def:fld-family-independent"]
def FldIndependent (F : Type*) {ι V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (v : ι → V) : Prop :=
  ∀ c : ι →₀ F, (c.sum fun i a => a • v i) = 0 → c = 0

/-- An independent family is Mathlib's `LinearIndependent`. -/
theorem fldIndependent_iff {ι : Type*} (v : ι → V) :
    FldIndependent F v ↔ LinearIndependent F v := by
  simp only [FldIndependent, linearIndependent_iff, Finsupp.linearCombination_apply]

/-- A basis of `V` is an independent family `(v_i)` whose span is `V`. -/
@[book "def:fld-basis-family"]
def FldIsBasis (F : Type*) {ι V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (v : ι → V) : Prop :=
  LinearIndependent F v ∧ Submodule.span F (Set.range v) = ⊤

/-- A basis is a family that comes from Mathlib's `Basis`. -/
theorem fldIsBasis_iff {ι : Type*} (v : ι → V) :
    FldIsBasis F v ↔ ∃ b : Basis ι F V, ⇑b = v := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Basis.mk h1 h2.ge, Basis.coe_mk _ _⟩
  · rintro ⟨b, rfl⟩
    exact ⟨b.linearIndependent, b.span_eq⟩

/-- Let `F` be a countable field. Then the space `F^ℕ` has no finite or countable basis.

In Lean: a basis indexed by `ι` makes `ι` not countable. -/
@[book "prop:fld-sequences-no-countable-basis"]
theorem fld_sequences_no_countable_basis [Countable F] {ι : Type*} (b : Basis ι F (ℕ → F)) :
    ¬Countable ι := by
  classical
  intro hι
  have hc : Countable (ℕ → F) := b.repr.toEquiv.injective.countable
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → F)
  obtain ⟨m, hm⟩ := hg fun n => if g n n = 0 then 1 else 0
  have := congrFun hm m
  by_cases h : g m m = 0 <;> simp [h] at this

/-! ### Zorn's lemma and the existence of bases -/

/-- A chain in a partially ordered set `P` is a subset `C` of `P` in which any two elements are
comparable.

In Lean: `fld_chain` shows that a chain is Mathlib's `IsChain (· ≤ ·) C`. -/
@[book "def:fld-chain"]
def FldChain {P : Type*} [PartialOrder P] (C : Set P) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≤ y ∨ y ≤ x

/-- A chain is Mathlib's `IsChain (· ≤ ·) C`. -/
theorem fld_chain {P : Type*} [PartialOrder P] (C : Set P) :
    IsChain (· ≤ ·) C ↔ FldChain C := by
  constructor
  · intro h x hx y hy
    by_cases hxy : x = y
    · exact Or.inl hxy.le
    · exact h hx hy hxy
  · exact fun h x hx y hy _ => h x hx y hy

/-- Let `P` be a nonempty partially ordered set in which every chain has an upper bound in `P`.
Then `P` has a maximal element.

In Lean: the empty chain has an upper bound, so `P` is not assumed nonempty. -/
@[book "thm:fld-zorn"]
theorem fld_zorn {P : Type*} [PartialOrder P]
    (h : ∀ C : Set P, IsChain (· ≤ ·) C → ∃ u, ∀ x ∈ C, x ≤ u) : ∃ m : P, IsMax m :=
  zorn_le fun C hC => let ⟨u, hu⟩ := h C hC; ⟨u, fun x hx => hu x hx⟩

/-- Let `V` be a vector space. Each independent set `S` in `V` is part of a basis of `V`. Each
spanning set `T` of `V` contains a basis of `V`. In particular, `V` has a basis. -/
@[book "thm:fld-basis-exists"]
theorem fld_basis_exists (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    (∀ S : Set V, LinearIndepOn F id S →
      ∃ B, S ⊆ B ∧ LinearIndepOn F id B ∧ Submodule.span F B = ⊤) ∧
    (∀ T : Set V, Submodule.span F T = ⊤ →
      ∃ B ⊆ T, LinearIndepOn F id B ∧ Submodule.span F B = ⊤) ∧
    Nonempty (Basis (Basis.ofVectorSpaceIndex F V) F V) := by
  refine ⟨fun S hS => ?_, fun T hT => ?_, ⟨Basis.ofVectorSpace F V⟩⟩
  · obtain ⟨B, -, hSB, hsp, hB⟩ := exists_linearIndepOn_id_extension hS (Set.subset_univ S)
    exact ⟨B, hSB, hB, eq_top_iff.2 fun x _ => hsp (Set.mem_univ x)⟩
  · obtain ⟨B, hBT, hsp, hB⟩ := exists_linearIndependent F T
    exact ⟨B, hBT, hB, hsp.trans hT⟩

/-- Any two bases of a vector space have the same cardinality. -/
@[book "thm:fld-dimension-invariant"]
theorem fld_dimension_invariant {ι ι' : Type*} (b : Basis ι F V) (b' : Basis ι' F V) :
    Nonempty (ι ≃ ι') :=
  lift_mk_eq'.1 (mk_eq_mk_of_basis b b')

/-- Every basis of `ℝ` over `ℚ` is uncountable. -/
@[book "prop:fld-r-over-q"]
theorem fld_r_over_q {ι : Type*} (b : Basis ι ℚ ℝ) : Uncountable ι := by
  by_contra h
  rw [not_uncountable_iff] at h
  have : Countable ℝ := b.repr.toEquiv.injective.countable
  exact not_countable this

/-! ### Linear maps -/

/-- The set `Hom(V, W)` of the linear maps from `V` to `W`, with `(S + T)v = Sv + Tv` and
`(cT)v = c(Tv)`, is the space of linear maps from `V` to `W`.

In Lean: the space is `V →ₗ[F] W`, and `fld_hom_space` gives its two operations. -/
@[book "def:fld-hom-space"]
abbrev FldHom (F V W : Type*) [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
    [Module F W] : Type _ :=
  V →ₗ[F] W

/-- The sum and the multiples in `V →ₗ[F] W` are taken at each vector. -/
theorem fld_hom_space (S T : V →ₗ[F] W) (c : F) (v : V) :
    (S + T) v = S v + T v ∧ (c • T) v = c • T v :=
  ⟨rfl, rfl⟩

/-- Let `(v_i)` be a basis of `V`, and let `(w_i)` be any family in `W` with the same index set.
There is exactly one linear map `T : V → W` with `T v_i = w_i` for all `i`. -/
@[book "thm:fld-free-on-basis"]
theorem fld_free_on_basis {ι : Type*} (b : Basis ι F V) (w : ι → W) :
    ∃! T : V →ₗ[F] W, ∀ i, T (b i) = w i :=
  ⟨b.constr F w, fun i => b.constr_basis F w i,
    fun T hT => b.ext fun i => by rw [hT, b.constr_basis]⟩

/-- If `V` and `W` are finite-dimensional, then `dim Hom(V, W) = dim V · dim W`.

In Lean: the statement is on the dimension of the space of linear maps.

Partial: The basis `E_ij` is left out. -/
@[book "prop:fld-dim-hom"]
theorem fld_dim_hom [FiniteDimensional F V] [FiniteDimensional F W] :
    finrank F (V →ₗ[F] W) = finrank F V * finrank F W :=
  Module.finrank_linearMap F F V W

/-! ### Change of field -/

/-- Let `F` be a subfield of `K`, and let `V` be a space over `K`. The same set `V`, with the
multiples `c v` only for `c` in `F`, is a space over `F`.

In Lean: `K` is an `F`-algebra, and the space over `F` is `RestrictScalars F K V`. -/
@[book "def:fld-restriction-of-scalars"]
abbrev FldRestrict (F K V : Type*) [Field F] [Field K] [Algebra F K] [AddCommGroup V]
    [Module K V] : Type _ :=
  RestrictScalars F K V

/-- In `RestrictScalars F K V`, the multiple `c v` is the multiple by the image of `c` in
`K`. -/
theorem fld_restriction_of_scalars (F K V : Type*) [Field F] [Field K] [Algebra F K]
    [AddCommGroup V] [Module K V] (c : F) (v : RestrictScalars F K V) :
    c • v = (RestrictScalars.addEquiv F K V).symm
      (algebraMap F K c • RestrictScalars.addEquiv F K V v) :=
  rfl

/-- Let `F` be a subfield of `K`. The degree of the extension is `[K : F] = dim_F K`. -/
@[book "def:fld-extension-degree"]
noncomputable def fldDegree (F K : Type*) [Field F] [Field K] [Algebra F K] : Cardinal :=
  Module.rank F K

/-- The extension is finite when its degree is finite. -/
theorem fldDegree_lt_aleph0 (F K : Type*) [Field F] [Field K] [Algebra F K] :
    fldDegree F K < ℵ₀ ↔ FiniteDimensional F K :=
  Module.rank_lt_aleph0_iff

/-- Let `F` be a subfield of `K`, and let `V` be a space over `K`. If `(a_i)` is a basis of `K`
over `F` and `(v_j)` is a basis of `V` over `K`, then the products `a_i v_j` form a basis of `V`
over `F`. In finite dimension, `dim_F V = [K : F] · dim_K V`. -/
@[book "thm:fld-tower"]
theorem fld_tower {K : Type*} [Field K] [Algebra F K] [Module K W] [IsScalarTower F K W]
    {ι κ : Type*} (a : Basis ι F K) (v : Basis κ K W) :
    (∀ i j, a.smulTower v (i, j) = a i • v j) ∧ finrank F W = finrank F K * finrank K W :=
  ⟨fun i j => a.smulTower_apply v (i, j), (Module.finrank_mul_finrank F K W).symm⟩

/-- A finite field `F` has `p^n` elements, where `p = char F` is a prime.

In Lean: the exponent `n` is at least `1`.

Partial: That `n` is the dimension `[F : 𝔽_p]` is left out. -/
@[book "prop:fld-finite-field-size"]
theorem fld_finite_field_size (F : Type*) [Field F] [Fintype F] :
    (ringChar F).Prime ∧ ∃ n : ℕ, 0 < n ∧ Fintype.card F = ringChar F ^ n := by
  obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
  exact ⟨hp, n, n.pos, hn⟩

end Math3.A2
