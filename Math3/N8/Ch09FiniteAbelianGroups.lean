/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Math3.Core

/-!
# N8 Chapter 9: Fourier analysis on finite abelian groups

The statements of Chapter 9 of N8 Fourier Analysis. A finite abelian group `G` is an additive
commutative group with `[Fintype G]`. Its characters are Mathlib's `AddChar G ℂ`, and the group
`Ĝ` of characters is written additively in Mathlib: the sum `χ + ψ` of two characters is the
pointwise product `χ ψ` of the book, and `0` is the trivial character `χ₀`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.N8

open Complex
open scoped Real ComplexConjugate

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-! ### Characters -/

/-- A character of `G`: a function `χ : G → ℂ` with `|χ(x)| = 1` and `χ(x + y) = χ(x) χ(y)`. -/
@[book "def:fagr-character"]
def FagrCharacter (χ : G → ℂ) : Prop :=
  (∀ x, ‖χ x‖ = 1) ∧ ∀ x y, χ (x + y) = χ x * χ y

omit [Fintype G] in
/-- The characters of a finite abelian group are the functions of Mathlib's `AddChar G ℂ`. -/
theorem fagr_character_iff [Finite G] (χ : G → ℂ) :
    FagrCharacter χ ↔ ∃ ψ : AddChar G ℂ, ⇑ψ = χ := by
  constructor
  · rintro ⟨h1, h2⟩
    have h0 : χ 0 ≠ 0 := fun h => by simpa [h] using h1 0
    have h00 : χ 0 * χ 0 = χ 0 * 1 := by rw [← h2, add_zero, mul_one]
    exact ⟨⟨χ, mul_left_cancel₀ h0 h00, h2⟩, rfl⟩
  · rintro ⟨ψ, rfl⟩
    exact ⟨fun x => ψ.norm_apply x, fun x y => ψ.map_add_eq_mul x y⟩

/-- The characters `χ_k(j) = e^{2πijk/N}` of `ℤ/Nℤ`: the map `k ↦ χ_k` is Mathlib's
`AddChar.zmodAddEquiv`, a bijection from `ℤ/Nℤ` onto the characters, with `χ_{k+l} = χ_k χ_l`. -/
@[book "prop:fagr-cyclic-characters"]
theorem fagr_cyclic_characters (N : ℕ) [NeZero N] :
    (∀ k j : ℤ, AddChar.zmodAddEquiv (k : ZMod N) (j : ZMod N) =
      cexp (2 * π * I * j * k / N)) ∧
    Function.Bijective (AddChar.zmodAddEquiv (n := N)) ∧
    ∀ k l j : ZMod N, AddChar.zmodAddEquiv (k + l) j =
      AddChar.zmodAddEquiv k j * AddChar.zmodAddEquiv l j := by
  refine ⟨fun k j => ?_, AddChar.zmodAddEquiv.bijective, fun k l j => ?_⟩
  · have h : AddChar.zmodAddEquiv (k : ZMod N) (j : ZMod N) =
        ((AddChar.zmod N k j : Circle) : ℂ) := rfl
    rw [h, AddChar.zmod_intCast, Circle.coe_exp]
    congr 1
    push_cast
    ring
  · rw [map_add, AddChar.add_apply]

/-- Orthogonality: `(1/|G|) ∑_x χ(x)` is `1` for the trivial character and `0` for the others,
and `⟨χ, ψ⟩ = (1/|G|) ∑_x conj(χ(x)) ψ(x)` is `1` if `χ = ψ` and `0` otherwise. -/
@[book "thm:fagr-orthogonality"]
theorem fagr_orthogonality [DecidableEq (AddChar G ℂ)] :
    (∀ χ : AddChar G ℂ, (Fintype.card G : ℂ)⁻¹ * ∑ x, χ x = if χ = 0 then 1 else 0) ∧
    ∀ χ ψ : AddChar G ℂ,
      (Fintype.card G : ℂ)⁻¹ * ∑ x, conj (χ x) * ψ x = if χ = ψ then 1 else 0 := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : ∀ χ : AddChar G ℂ,
      (Fintype.card G : ℂ)⁻¹ * ∑ x, χ x = if χ = 0 then 1 else 0 := by
    intro χ
    rw [AddChar.sum_eq_ite]
    by_cases h : χ = 0
    · rw [ite_eq_left h, ite_eq_left h, inv_mul_cancel₀ hc]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  refine ⟨h1, fun χ ψ => ?_⟩
  have h : ∀ x, conj (χ x) * ψ x = (ψ - χ) x := fun x => by
    rw [sub_eq_add_neg, AddChar.add_apply, AddChar.neg_apply, AddChar.map_neg_eq_conj, mul_comm]
  simp only [h]
  rw [h1 (ψ - χ)]
  exact if_congr (sub_eq_zero.trans eq_comm) rfl rfl

/-- The dual group `Ĝ`: the characters of `G`, Mathlib's `AddChar G ℂ`, with the pointwise
product, which Mathlib writes as `+`. -/
@[book "def:fagr-dual-group"]
abbrev FagrDualGroup (G : Type*) [AddCommGroup G] : Type _ :=
  AddChar G ℂ

/-- `|Ĝ| = |G|`, and for each `x ≠ 0` there is a character with `χ(x) ≠ 1`.

Partial: That each character of a subgroup `H` is the restriction of exactly `|G|/|H|` characters of
`G` is left out. -/
@[book "thm:fagr-dual-size"]
theorem fagr_dual_size :
    Fintype.card (FagrDualGroup G) = Fintype.card G ∧
      ∀ x : G, x ≠ 0 → ∃ χ : FagrDualGroup G, χ x ≠ 1 :=
  ⟨AddChar.card_eq, fun _ hx => AddChar.exists_apply_ne_zero.mpr hx⟩

/-! ### The Fourier transform -/

/-- The Fourier transform `f̂(χ) = (1/|G|) ∑_x f(x) conj(χ(x))` on `G`. -/
@[book "def:fagr-fourier"]
noncomputable def fagrFourier (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x, f x * conj (χ x)

/-- Fourier inversion: `f(x) = ∑_χ f̂(χ) χ(x)`. -/
@[book "thm:fagr-inversion"]
theorem fagr_inversion (f : G → ℂ) (x : G) :
    f x = ∑ χ : AddChar G ℂ, fagrFourier f χ * χ x := by
  classical
  have h : ∀ (χ : AddChar G ℂ) (y : G), conj (χ y) * χ x = χ (x - y) := fun χ y => by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, mul_comm]
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc f x = (Fintype.card G : ℂ)⁻¹ * ∑ y, f y * ∑ χ : AddChar G ℂ, χ (x - y) := by
        simp only [AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
        rw [inv_mul_eq_div, mul_div_assoc, div_self hc, mul_one]
    _ = ∑ χ : AddChar G ℂ, fagrFourier f χ * χ x := by
        simp only [fagrFourier, Finset.mul_sum, Finset.sum_mul, ← h]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun y _ => ?_
        ring

/-- Plancherel's identity `(1/|G|) ∑_x conj(f(x)) g(x) = ∑_χ conj(f̂(χ)) ĝ(χ)`. The second
identity of the book is its case `g = f`. -/
@[book "thm:fagr-plancherel"]
theorem fagr_plancherel (f g : G → ℂ) :
    (Fintype.card G : ℂ)⁻¹ * ∑ x, conj (f x) * g x =
      ∑ χ : AddChar G ℂ, conj (fagrFourier f χ) * fagrFourier g χ := by
  have hg : ∀ x, g x = ∑ χ : AddChar G ℂ, fagrFourier g χ * χ x := fagr_inversion g
  have hf : ∀ χ : AddChar G ℂ,
      conj (fagrFourier f χ) = (Fintype.card G : ℂ)⁻¹ * ∑ x, conj (f x) * χ x := by
    intro χ
    simp only [fagrFourier, map_mul, map_inv₀, map_natCast, map_sum, Complex.conj_conj]
  calc (Fintype.card G : ℂ)⁻¹ * ∑ x, conj (f x) * g x
      = (Fintype.card G : ℂ)⁻¹ * ∑ x, conj (f x) *
          ∑ χ : AddChar G ℂ, fagrFourier g χ * χ x := by
        simp only [← hg]
    _ = ∑ χ : AddChar G ℂ, conj (fagrFourier f χ) * fagrFourier g χ := by
        simp only [hf, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun x _ => ?_
        ring

/-- The convolution `(f * g)(x) = (1/|G|) ∑_y f(x - y) g(y)` on `G`. -/
@[book "def:fagr-convolution"]
noncomputable def fagrConv (f g : G → ℂ) (x : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ y, f (x - y) * g y

/-- The transform of the translate `f(x - a)` is `conj(χ(a)) f̂(χ)`, and the transform of `f * g` is
`f̂ ĝ`.

Partial: The commutativity `f * g = g * f` and the transform of the product `fg` are left out. -/
@[book "prop:fagr-convolution"]
theorem fagr_convolution (f g : G → ℂ) (a : G) (χ : AddChar G ℂ) :
    fagrFourier (fun x => f (x - a)) χ = conj (χ a) * fagrFourier f χ ∧
      fagrFourier (fagrConv f g) χ = fagrFourier f χ * fagrFourier g χ := by
  have key : ∀ y, ∑ x, f (x - y) * conj (χ x) = conj (χ y) * ∑ z, f z * conj (χ z) := by
    intro y
    rw [← Equiv.sum_comp (Equiv.addRight y)]
    simp only [Equiv.coe_addRight, add_sub_cancel_right, AddChar.map_add_eq_mul, map_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  refine ⟨?_, ?_⟩
  · simp only [fagrFourier]
    rw [key]
    ring
  · have hs : ∀ S : ℂ, ∑ y, g y * (conj (χ y) * S) = (∑ y, g y * conj (χ y)) * S := by
      intro S
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    calc fagrFourier (fagrConv f g) χ
        = (Fintype.card G : ℂ)⁻¹ * (Fintype.card G : ℂ)⁻¹ *
            ∑ y, g y * ∑ x, f (x - y) * conj (χ x) := by
          simp only [fagrFourier, fagrConv, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          ring
      _ = fagrFourier f χ * fagrFourier g χ := by
          simp only [key]
          rw [hs, fagrFourier, fagrFourier]
          ring

omit [Fintype G] in
/-- The double dual: `x ↦ e_x`, with `e_x(χ) = χ(x)`, is an isomorphism from `G` onto the dual
group of `Ĝ`. -/
@[book "thm:fagr-double-dual"]
theorem fagr_double_dual [Finite G] :
    ∃ e : G ≃+ AddChar (AddChar G ℂ) ℂ, ∀ (x : G) (χ : AddChar G ℂ), e x χ = χ x :=
  ⟨AddChar.doubleDualEquiv, fun _ _ => rfl⟩

/-! ### Dirichlet characters -/

open Classical in
/-- The Dirichlet character modulo `q` of a character `χ` of `(ℤ/qℤ)ˣ`: `χ(n mod q)` when
`gcd(n, q) = 1`, that is when `n mod q` is a unit, and `0` otherwise. The character `χ` is a
homomorphism to `ℂˣ`; its values have absolute value `1`, since `(ℤ/qℤ)ˣ` is finite. -/
@[book "def:fagr-dirichlet-character"]
noncomputable def fagrDirichletCharacter {q : ℕ} (χ : (ZMod q)ˣ →* ℂˣ) (n : ℤ) : ℂ :=
  if h : IsUnit (n : ZMod q) then (χ h.unit : ℂ) else 0

/-- The indicator function of a residue class as a linear combination of characters: for `a` prime
to `q`,
`(1/φ(q)) ∑_χ conj(χ(a)) χ(n)` is `1` if `n ≡ a (mod q)` and `0` otherwise. The sum runs over
Mathlib's `DirichletCharacter ℂ q`, and `conj(χ(a))` is written `χ(a⁻¹)`, its value for a
unit `a`. -/
@[book "prop:fagr-progression"]
theorem fagr_progression (q : ℕ) [NeZero q] {a : ZMod q} (ha : IsUnit a) (n : ℤ) :
    (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ n =
      if (n : ZMod q) = a then 1 else 0 := by
  have hq : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by simpa using NeZero.ne q)
  rw [DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) ha]
  by_cases h : (n : ZMod q) = a
  · rw [ite_eq_left h.symm, ite_eq_left h,
      inv_mul_cancel₀ hq]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h,
      mul_zero]

end Math3.N8
