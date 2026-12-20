/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Math3.A3.Ch07Products

/-!
# A3 Chapter 8: Finitely Generated Abelian Groups

This module states and proves the results of Chapter 8 of the volume A3 Groups. It uses the
names of Mathlib: `AddGroup.FG` for finitely generated groups, `AddCommGroup.torsion` for the
torsion subgroup, `IsAddTorsionFree` for torsion-free groups, `Module.Free ℤ` and
`Module.finrank ℤ` for free abelian groups and their rank, `Module.Basis.is_basis_iff_det` for
bases of `ℤ^n`, `Submodule.natAbs_det_basis_change` for the index of a lattice,
`AddCommGroup.equiv_free_prod_directSum_zmod` and `AddCommGroup.equiv_directSum_zmod_of_finite`
for the structure theorem, `Monoid.exponent` for the exponent, `isCyclic_subgroup_units` for
finite subgroups of a field, and `ZMod.isCyclic_units_iff` for the cyclic groups `U(n)`.

Mathlib states the structure theorem with the elementary divisors, the prime powers `p_i^{a_i}`.
It does not have the invariant factors `d_1 ∣ ... ∣ d_t`, the Smith form with its divisibility
chain, or the uniqueness of the elementary divisors. So the module ties `thm:fab-structure` to
the existence in the form with elementary divisors, defines the Smith form, and does not state
`thm:fab-smith`, `prop:fab-smith-minors`, `thm:fab-uniqueness`, `def:fab-invariant-factors` or
`def:fab-elementary-divisors`. It also does not state `lem:fab-change-presentation`, a change of
presentation by unimodular matrices, or `prop:fab-count-p-power`, a count of groups up to
isomorphism. Of `cor:fab-torsion-free` it proves part 2, and of `prop:fab-index-det` the case
`det A ≠ 0`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A3

section Generation

variable (G : Type*) [AddCommGroup G]

/-- **Definition (Finitely generated abelian group).** An abelian group `G` is finitely
generated when `G = ⟨g_1, ..., g_n⟩` for finitely many elements `g_i`. In Mathlib this is
`AddGroup.FG G`. -/
@[book "def:fab-finitely-generated"]
abbrev IsFinitelyGenerated : Prop :=
  AddGroup.FG G

/-- **Proposition (Quotients of `ℤ^n`).** An abelian group `G` is finitely generated exactly when
`G ≅ ℤ^n / K` for some `n` and a subgroup `K` of `ℤ^n`. -/
@[book "prop:fab-quotient-of-zn"]
theorem fg_iff_quotient :
    AddGroup.FG G ↔ ∃ (n : ℕ) (K : AddSubgroup (Fin n → ℤ)), Nonempty (((Fin n → ℤ) ⧸ K) ≃+ G) := by
  constructor
  · intro h
    obtain ⟨n, f, hf⟩ := AddSubgroup.fg_iff_exists_fin_addMonoidHom.mp (AddGroup.fg_def.mp h)
    exact ⟨n, f.ker,
      ⟨QuotientAddGroup.quotientKerEquivOfSurjective f (AddMonoidHom.range_eq_top.mp hf)⟩⟩
  · rintro ⟨n, K, ⟨e⟩⟩
    have : AddGroup.FG (Fin n → ℤ) := Module.Finite.iff_addGroup_fg.mp inferInstance
    exact AddGroup.fg_of_surjective (f := e.toAddMonoidHom.comp (QuotientAddGroup.mk' K))
      (e.surjective.comp (QuotientAddGroup.mk'_surjective K))

/-- **Definition (Torsion subgroup).** The torsion subgroup `T(G)` is the set of the elements of
`G` of finite order. In Mathlib it is `AddCommGroup.torsion G`. -/
@[book "def:fab-torsion"]
abbrev torsion : AddSubgroup G :=
  AddCommGroup.torsion G

/-- **Proposition (The quotient by the torsion is torsion-free).** For every abelian group `G`,
the quotient `G / T(G)` is torsion-free. -/
@[book "prop:fab-torsion-quotient"]
theorem torsion_quotient : IsAddTorsionFree (G ⧸ torsion G) :=
  inferInstance

end Generation

section Free

/-- **Definition (Free abelian group).** A free abelian group is an abelian group with a finite
basis. In Mathlib this is a free and finite `ℤ`-module. -/
@[book "def:fab-free-abelian"]
abbrev IsFreeAbelian (F : Type*) [AddCommGroup F] : Prop :=
  Module.Free ℤ F ∧ Module.Finite ℤ F

/-- **Proposition (Bases of `ℤ^n`).** The rows of an `n × n` matrix `B` of integers form a basis
of `ℤ^n` exactly when `det B = ±1`. -/
@[book "prop:fab-unimodular"]
theorem rows_basis_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) :
    (LinearIndependent ℤ B.row ∧ Submodule.span ℤ (Set.range B.row) = ⊤) ↔
      B.det = 1 ∨ B.det = -1 := by
  rw [Module.Basis.is_basis_iff_det (Pi.basisFun ℤ (Fin n)), Module.Basis.det_apply,
    Module.Basis.coePiBasisFun.toMatrix_eq_transpose, ← Int.isUnit_iff]
  exact iff_of_eq (congrArg IsUnit (Matrix.det_transpose B))

/-- **Theorem (The rank is well defined).** If `ℤ^m ≅ ℤ^n`, then `m = n`. -/
@[book "thm:fab-rank-invariant"]
theorem rank_invariant {m n : ℕ} (e : (Fin m → ℤ) ≃+ (Fin n → ℤ)) : m = n := by
  simpa using e.toIntLinearEquiv.finrank_eq

/-- **Definition (Rank).** The rank of a free abelian group is the number of elements of a basis.
In Mathlib it is `Module.finrank ℤ F`. -/
@[book "def:fab-rank"]
noncomputable abbrev rank (F : Type*) [AddCommGroup F] : ℕ :=
  Module.finrank ℤ F

/-- **Theorem (Subgroups of `ℤ^n`).** Every subgroup `H` of `ℤ^n` is free of rank at most `n`.
The subgroups of `ℤ^n` are its `ℤ`-submodules. -/
@[book "thm:fab-subgroup-free"]
theorem subgroup_free {n : ℕ} (H : Submodule ℤ (Fin n → ℤ)) :
    Module.Free ℤ H ∧ Module.finrank ℤ H ≤ n :=
  ⟨Module.Free.of_basis (Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) H).2,
    (Submodule.finrank_le H).trans_eq (Module.finrank_fin_fun ℤ)⟩

/-- **Corollary (Subgroups are finitely generated).** Every subgroup of a finitely generated
abelian group is finitely generated. -/
@[book "cor:fab-subgroup-fg"]
theorem subgroup_fg {G : Type*} [AddCommGroup G] [AddGroup.FG G] (H : AddSubgroup G) :
    AddGroup.FG H := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  exact Module.Finite.iff_addGroup_fg.mp (inferInstance : Module.Finite ℤ H.toIntSubmodule)

/-- **Proposition (The index is the determinant).** Let `A` be an `n × n` matrix of integers
with `det A ≠ 0`, and let `R(A)` be the span of its rows. Then `ℤ^n / R(A)` has `|det A|`
elements. -/
@[book "prop:fab-index-det"]
theorem card_quotient_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) :
    Nat.card ((Fin n → ℤ) ⧸ Submodule.span ℤ (Set.range A.row)) = A.det.natAbs := by
  have hli := A.linearIndependent_rows_of_det_ne_zero hA
  have hc : Subtype.val ∘ Module.Basis.span hli = A.row :=
    funext (Module.Basis.coe_span_apply hli)
  rw [← Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin n)) _ (Module.Basis.span hli), hc,
    Module.Basis.det_apply, Module.Basis.coePiBasisFun.toMatrix_eq_transpose]
  exact congrArg Int.natAbs (Matrix.det_transpose A)

end Free

section Structure

/-- **Theorem (Finitely generated abelian groups).** Every finitely generated abelian group is
isomorphic to `ℤ^s × Z/q_1 × ... × Z/q_k`, where the `q_i` are prime powers. The book states
the theorem with invariant factors `d_1 ∣ ... ∣ d_t`; Mathlib states it with the elementary
divisors, and its uniqueness part is not in Mathlib. -/
@[book "thm:fab-structure"]
theorem structure_theorem (G : Type*) [AddCommGroup G] [AddGroup.FG G] :
    ∃ (n : ℕ) (ι : Type) (_ : Fintype ι) (p : ι → ℕ) (_ : ∀ i, (p i).Prime) (e : ι → ℕ),
      Nonempty (G ≃+ (Fin n →₀ ℤ) × DirectSum ι fun i => ZMod (p i ^ e i)) :=
  AddCommGroup.equiv_free_prod_directSum_zmod G

/-- **Corollary (Torsion-free groups are free), part 2.** A finitely generated torsion-free
abelian group is free. -/
@[book "cor:fab-torsion-free"]
theorem free_of_torsionFree (G : Type*) [AddCommGroup G] [AddGroup.FG G] [IsAddTorsionFree G] :
    Module.Free ℤ G := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have : HasUniqueDiv G :=
    ⟨fun _ hn a b h => eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all a b) h⟩
  infer_instance

/-- **Definition (Smith form).** An `m × n` matrix `D` of integers is in Smith form when
`d_{ij} = 0` for `i ≠ j`, the diagonal entries are at least `0`, and each diagonal entry divides
the next one. -/
@[book "def:fab-smith-form"]
def IsSmithForm {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  (∀ (i : Fin m) (j : Fin n), (i : ℕ) ≠ j → D i j = 0) ∧
    (∀ (i : Fin m) (j : Fin n), (i : ℕ) = j → 0 ≤ D i j) ∧
    ∀ (i i' : Fin m) (j j' : Fin n), (i : ℕ) = j → (i' : ℕ) = j' → (i' : ℕ) = i + 1 →
      D i j ∣ D i' j'

/-- **Corollary (Prime power factors).** Every finite abelian group is isomorphic to a product
`Z/p_1^{a_1} × ... × Z/p_k^{a_k}` of cyclic groups of prime power order. The uniqueness of the
list is not in Mathlib. -/
@[book "cor:fab-elementary"]
theorem elementary_divisors (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℕ) (_ : ∀ i, (p i).Prime) (e : ι → ℕ),
      Nonempty (G ≃+ DirectSum ι fun i => ZMod (p i ^ e i)) :=
  AddCommGroup.equiv_directSum_zmod_of_finite G

end Structure

section Applications

/-- **Definition (Exponent).** The exponent of a finite group `G` is the least `m ≥ 1` with
`g^m = e` for every `g ∈ G`. In Mathlib it is `Monoid.exponent G`. -/
@[book "def:fab-exponent"]
noncomputable abbrev exponent (G : Type*) [Monoid G] : ℕ :=
  Monoid.exponent G

/-- **Proposition (The exponent is an order).** A finite abelian group `G` has an element whose
order is the exponent of `G`. So `G` is cyclic exactly when its exponent is `|G|`. -/
@[book "prop:fab-exponent-element"]
theorem exponent_element (G : Type*) [CommGroup G] [Finite G] :
    (∃ g : G, orderOf g = Monoid.exponent G) ∧ (IsCyclic G ↔ Monoid.exponent G = Nat.card G) :=
  ⟨Monoid.exists_orderOf_eq_exponent Monoid.ExponentExists.of_finite,
    IsCyclic.iff_exponent_eq_card⟩

/-- **Proposition (Finite subgroups of a field are cyclic).** A finite subgroup `H` of the group
`F^×` of a field `F` is cyclic. In particular `U(p)` is cyclic for every prime `p`. -/
@[book "prop:fab-field-cyclic"]
theorem field_units_cyclic (F : Type*) [Field F] (H : Subgroup Fˣ) [Finite H] :
    IsCyclic H ∧ ∀ (p : ℕ) [Fact p.Prime], IsCyclic (ZMod p)ˣ :=
  ⟨inferInstance, fun _ _ => inferInstance⟩

/-- **Proposition (The groups of units modulo a prime power).** If `p` is an odd prime and
`k ≥ 1`, then `U(p^k)` is cyclic of order `p^{k-1}(p - 1)`. The group `U(2^k)` is cyclic exactly
when `k ≤ 2`. -/
@[book "prop:fab-units-structure"]
theorem units_prime_pow :
    (∀ p : ℕ, p.Prime → p ≠ 2 → ∀ k : ℕ, 1 ≤ k →
      IsCyclic (ZMod (p ^ k))ˣ ∧ Nat.card (ZMod (p ^ k))ˣ = p ^ (k - 1) * (p - 1)) ∧
      ∀ k : ℕ, IsCyclic (ZMod (2 ^ k))ˣ ↔ k ≤ 2 := by
  refine ⟨fun p hp hp2 k hk => ⟨ZMod.isCyclic_units_of_prime_pow p hp hp2 k, ?_⟩,
    ZMod.isCyclic_units_two_pow_iff⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hk]

/-- **Lemma (Powers of `1 + p`).** Let `p` be an odd prime. For every `j ≥ 0`,
`(1 + p)^{p^j} ≡ 1 + p^{j+1} (mod p^{j+2})`. -/
@[book "lem:fab-one-plus-p"]
theorem one_add_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (j : ℕ) :
    (1 + p : ℤ) ^ (p ^ j) ≡ 1 + (p : ℤ) ^ (j + 1) [ZMOD (p : ℤ) ^ (j + 2)] := by
  have h3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hdvd : (p : ℤ) * p * p ∣ (p : ℤ) ^ p := by
    have h : (p : ℤ) * p * p = (p : ℤ) ^ 3 := by ring
    rw [h]
    exact pow_dvd_pow _ h3
  obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq (u := (p : ℤ)) (v := (p : ℤ)) hp
    dvd_rfl hdvd 1 j
  rw [mul_one] at hy
  rw [hy, Int.modEq_iff_dvd]
  exact ⟨-y, by ring⟩

/-- **Corollary (When is `U(n)` cyclic?).** The group `U(n)` is cyclic exactly when `n` is `1`,
`2`, `4`, `p^k` or `2p^k` for an odd prime `p` and `k ≥ 1`. In Lean `ZMod 0 = ℤ`, whose group of
units `{±1}` is also cyclic. -/
@[book "cor:fab-units-cyclic"]
theorem units_cyclic_iff (n : ℕ) :
    IsCyclic (ZMod n)ˣ ↔ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 4 ∨
      ∃ p m : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ m ∧ (n = p ^ m ∨ n = 2 * p ^ m) :=
  ZMod.isCyclic_units_iff n

end Applications

end Math3.A3
