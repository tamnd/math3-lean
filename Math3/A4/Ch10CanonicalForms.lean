/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Module.Submodule.Invariant
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PrincipalIdealDomain
import Math3.A2.Ch07Rational
import Math3.Core

/-!
# A4 Chapter 10: Canonical Forms

The statements of Chapter 10 of A4 Rings. The module `V_T` of an operator is Mathlib's
`Module.AEval' T`, as in A2 (`Math3.A2.RcfModule`). Its submodules are the invariant subspaces by
`Module.AEval.mapSubmodule`, and its annihilator is the ideal of the minimal polynomial. The
classes of `1, x, …, x^{k-1}` in `F[x]/(d)` are the power basis `AdjoinRoot.powerBasis'`.

The presentation of `V_A` by `xI - A`, the rational and Jordan canonical forms with their
uniqueness, the similarity test, the change of field, the block counts, the Cayley-Hamilton
theorem from the invariant factors, the test for diagonalizability and the classes over a finite
field are not stated here: they need the invariant factor form of the structure theorem, which
Chapter 9 does not state. These are `thm:canf-presentation`, `def:canf-operator-presentation`,
`thm:canf-rational`, `thm:canf-similarity`, `prop:canf-field-extension`, `thm:canf-jordan`,
`prop:canf-block-count`, `thm:canf-cayley-hamilton`, `cor:canf-char-min`,
`prop:canf-diagonalizable` and `prop:canf-classes-gl2`.
-/

namespace Math3.A4

open Polynomial

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-! ### The module of an operator -/

/-- The module of the operator `T` is the `F[x]`-module `V_T` with the vectors of `V` as elements,
the sum of `V`, and the product `f · v = f(T) v`.

In Lean: this is Mathlib's `Module.AEval' T`, which is `Math3.A2.RcfModule T`. Its elements are
the `Module.AEval'.of T v`, and `Math3.A2.rcfModule_smul` gives the product. -/
@[book "def:canf-module-of-operator"]
abbrev CanfModule (T : Module.End F V) : Type _ :=
  Module.AEval' T

/-- For an `n × n` matrix `A` over `F`, `V_A` is the module `V_T` of `T(v) = Av` on `F^n`. -/
@[book "def:canf-module-of-operator"]
abbrev CanfMatrixModule {n : ℕ} (A : Matrix (Fin n) (Fin n) F) : Type _ :=
  Module.AEval' (Matrix.toLin' A)

/-- Let `T` be an operator on `V`, with `dim V = n`.

1. The submodules of `V_T` are the `T`-invariant subspaces of `V`.
2. The cyclic submodule `F[x] v` of `V_T` is the cyclic subspace `Z(v)` of A2.
3. Every element of `V_T` is a torsion element. So `V_T` is a finitely generated torsion module
   over `F[x]`, and its rank is `0`.

In Lean: in part 1, a subspace `W` is the set of vectors of a submodule `N` when `v ∈ W ↔ v ∈ N`
for each `v`. Part 1 and part 2 hold in each dimension. -/
@[book "prop:canf-submodules-invariant"]
theorem canf_submodules_invariant (T : Module.End F V) :
    (∀ W : Submodule F V, (∀ w ∈ W, T w ∈ W) ↔
      ∃ N : Submodule F[X] (CanfModule T), ∀ v : V, Module.AEval'.of T v ∈ N ↔ v ∈ W) ∧
    (∀ v w : V, Module.AEval'.of T w ∈ (F[X] ∙ Module.AEval'.of T v) ↔
      w ∈ Math3.A2.rcfCyclic T v) ∧
    (FiniteDimensional F V → Module.IsTorsion F[X] (CanfModule T) ∧
      Module.Finite F[X] (CanfModule T) ∧ Module.rank F[X] (CanfModule T) = 0) := by
  refine ⟨fun W => ⟨fun h => ?_, fun ⟨N, hN⟩ w hw => ?_⟩, fun v w => ?_, fun _ => ?_⟩
  · have hW : W ∈ (Algebra.lsmul F F V T).invtSubmodule :=
      (Module.End.mem_invtSubmodule _).mpr fun w hw => h w hw
    refine ⟨Module.AEval.mapSubmodule F V T ⟨W, hW⟩, fun v => ?_⟩
    rw [Module.AEval.mem_mapSubmodule_apply]
    rfl
  · have h1 := N.smul_mem (X : F[X]) ((hN w).mpr hw)
    rw [Module.AEval'.X_smul_of] at h1
    exact (hN _).mp h1
  · rw [Submodule.mem_span_singleton, Math3.A2.mem_rcfCyclic]
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨p, ?_⟩
      rw [Math3.A2.rcfModule_smul] at hp
      exact (Module.AEval'.of T).injective hp
    · rintro ⟨p, rfl⟩
      exact ⟨p, Math3.A2.rcfModule_smul T p v⟩
  · have hint : IsIntegral F T := Algebra.IsIntegral.isIntegral T
    have hkill : ∀ x : CanfModule T, minpoly F T • x = 0 := by
      intro x
      obtain ⟨v, rfl⟩ := (Module.AEval'.of T).surjective x
      rw [Math3.A2.rcfModule_smul, minpoly.aeval, LinearMap.zero_apply, map_zero]
    refine ⟨?_, inferInstance, ?_⟩
    · intro x
      exact ⟨⟨minpoly F T, mem_nonZeroDivisors_of_ne_zero (minpoly.ne_zero hint)⟩, hkill x⟩
    · exact rank_eq_zero_iff.mpr fun x => ⟨minpoly F T, minpoly.ne_zero hint, hkill x⟩

/-- `Ann(V_T) = (m_T)`, where `m_T` is the minimal polynomial of `T`. For `v ∈ V`,
`Ann(v) = (m_{T,v})`.

In Lean: `m_{T,v}` is the monic polynomial `m` of least degree with `m(T) v = 0`. The annihilator
of an element is Mathlib's `Ideal.torsionOf`. -/
@[book "prop:canf-annihilator-minpoly"]
theorem canf_annihilator_minpoly [FiniteDimensional F V] (T : Module.End F V) :
    (⊤ : Submodule F[X] (CanfModule T)).annihilator = Ideal.span {minpoly F T} ∧
    ∀ v : V, ∃ m : F[X], m.Monic ∧ aeval T m v = 0 ∧
      (∀ f : F[X], f ≠ 0 → aeval T f v = 0 → m.natDegree ≤ f.natDegree) ∧
      Ideal.torsionOf F[X] (CanfModule T) (Module.AEval'.of T v) = Ideal.span {m} := by
  have hsmul : ∀ (f : F[X]) (v : V), f • Module.AEval'.of T v = 0 ↔ aeval T f v = 0 := by
    intro f v
    rw [Math3.A2.rcfModule_smul, LinearEquiv.map_eq_zero_iff]
  refine ⟨?_, fun v => ?_⟩
  · ext f
    rw [Submodule.mem_annihilator, Ideal.mem_span_singleton,
      ← (Math3.A2.rcf_dictionary T T).2.2.1 f]
    constructor
    · intro h v
      exact (hsmul f v).mp (h _ Submodule.mem_top)
    · intro h x _
      obtain ⟨v, rfl⟩ := (Module.AEval'.of T).surjective x
      exact (hsmul f v).mpr (h v)
  · set I := Ideal.torsionOf F[X] (CanfModule T) (Module.AEval'.of T v) with hIdef
    have hmem : ∀ f, f ∈ I ↔ aeval T f v = 0 := fun f => by
      rw [hIdef, Ideal.mem_torsionOf_iff, hsmul]
    obtain ⟨g, hg⟩ := Submodule.IsPrincipal.principal I
    have hg0 : g ≠ 0 := by
      rintro rfl
      have hmin : minpoly F T ∈ I := (hmem _).mpr (by rw [minpoly.aeval, LinearMap.zero_apply])
      rw [hg, Submodule.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at hmin
      exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral T) hmin
    have hu : IsUnit (C (g.leadingCoeff)⁻¹) :=
      isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hg0)).isUnit
    have hspan : I = Ideal.span {g * C (g.leadingCoeff)⁻¹} := by
      rw [Ideal.span_singleton_mul_right_unit hu]
      exact hg
    have hm : g * C (g.leadingCoeff)⁻¹ ∈ I := by
      rw [hspan]
      exact Ideal.mem_span_singleton_self _
    refine ⟨g * C (g.leadingCoeff)⁻¹, monic_mul_leadingCoeff_inv hg0, (hmem _).mp hm,
      fun f hf hfv => ?_, hspan⟩
    have hfI : f ∈ I := (hmem f).mpr hfv
    rw [hspan, Ideal.mem_span_singleton] at hfI
    exact natDegree_le_of_dvd hfI hf

/-! ### The rational canonical form -/

/-- Let `A` be an `n × n` matrix over `F` with the invariant factors `d_1 ∣ d_2 ∣ ⋯ ∣ d_s`. The
matrix `R(A) = C(d_1) ⊕ C(d_2) ⊕ ⋯ ⊕ C(d_s)` is the rational canonical form of `A`.

In Lean: `canfRationalForm d` is the block diagonal matrix of the companion matrices
`Math3.A2.rcfCompanion (d i)`. It is `R(A)` when `d` is the list of the invariant factors of `A`,
that is when `Math3.A2.RcfInvariantFactors A d`. Its rows and columns are the pairs `(i, j)` with
`j < deg d_i`. -/
@[book "def:canf-rational-form"]
def canfRationalForm (d : List F[X]) :
    Matrix (Σ i : Fin d.length, Fin (d.get i).natDegree)
      (Σ i : Fin d.length, Fin (d.get i).natDegree) F :=
  Matrix.blockDiagonal' fun i => Math3.A2.rcfCompanion (d.get i)

/-- Let `d = x^k + a_{k-1}x^{k-1} + ⋯ + a_0` be monic of degree `k ≥ 1`. The classes
`1, x, …, x^{k-1}` form a basis of `F[x]/(d)` over `F`. In this basis, multiplication by `x` has
the matrix `C(d)`.

In Lean: `F[x]/(d)` is `AdjoinRoot d`, and the class of `x` is `AdjoinRoot.root d`. The basis is
the power basis `AdjoinRoot.powerBasis'`. The claim holds also for `k = 0`. -/
@[book "lem:canf-companion-basis"]
theorem canf_companion_basis (d : F[X]) (hd : d.Monic) :
    (∀ i : Fin d.natDegree,
      (AdjoinRoot.powerBasis' hd).basis i = AdjoinRoot.root d ^ (i : ℕ)) ∧
    LinearMap.toMatrix (AdjoinRoot.powerBasis' hd).basis (AdjoinRoot.powerBasis' hd).basis
      (LinearMap.mulLeft F (AdjoinRoot.root d)) = Math3.A2.rcfCompanion d := by
  have hb : ∀ i : Fin d.natDegree,
      (AdjoinRoot.powerBasis' hd).basis i = AdjoinRoot.root d ^ (i : ℕ) := fun i => by
    simp only [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  refine ⟨hb, ?_⟩
  have hb' : ∀ i : Fin d.natDegree,
      AdjoinRoot.powerBasisAux' hd i = AdjoinRoot.root d ^ (i : ℕ) := fun i => hb i
  change LinearMap.toMatrix (AdjoinRoot.powerBasisAux' hd) (AdjoinRoot.powerBasisAux' hd)
    (LinearMap.mulLeft F (AdjoinRoot.root d)) = _
  ext i j
  rw [LinearMap.toMatrix_apply, hb' j, LinearMap.mulLeft_apply, ← pow_succ',
    ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.powerBasisAux'_repr_apply_to_fun,
    AdjoinRoot.modByMonicHom_mk]
  simp only [Math3.A2.rcfCompanion, Matrix.of_apply]
  have hj := j.isLt
  have hi := i.isLt
  have hdeg : (d.natDegree : WithBot ℕ) = d.degree := (degree_eq_natDegree hd.ne_zero).symm
  split_ifs with h1 h2
  · have hlt : degree (X ^ ((j : ℕ) + 1) - d) < degree d := by
      refine degree_sub_lt_right ?_ hd.ne_zero ?_
      · rw [degree_X_pow, ← hdeg, h1]
      · rw [leadingCoeff_X_pow, hd.leadingCoeff]
    have hmod : X ^ ((j : ℕ) + 1) %ₘ d = X ^ ((j : ℕ) + 1) - d := by
      rw [modByMonic_eq_of_dvd_sub hd (p₂ := X ^ ((j : ℕ) + 1) - d) ⟨1, by ring⟩,
        (modByMonic_eq_self_iff hd).mpr hlt]
    rw [hmod, coeff_sub, coeff_X_pow]
    simp [show (i : ℕ) ≠ (j : ℕ) + 1 by omega]
  · have hlt : degree (X ^ ((j : ℕ) + 1) : F[X]) < degree d := by
      rw [degree_X_pow, ← hdeg]
      exact_mod_cast (by omega : (j : ℕ) + 1 < d.natDegree)
    rw [(modByMonic_eq_self_iff hd).mpr hlt, coeff_X_pow]
    simp [h2]
  · have hlt : degree (X ^ ((j : ℕ) + 1) : F[X]) < degree d := by
      rw [degree_X_pow, ← hdeg]
      exact_mod_cast (by omega : (j : ℕ) + 1 < d.natDegree)
    rw [(modByMonic_eq_self_iff hd).mpr hlt, coeff_X_pow]
    simp [h2]

end Math3.A4
