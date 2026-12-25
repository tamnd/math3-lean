/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.AdjointAction.Derivation
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.LinearAlgebra.CrossProduct
import Math3.Core

/-!
# A9 Chapter 1: Lie algebras

The statements of Chapter 1 of A9 Lie Algebras. A Lie algebra over `k` is Mathlib's pair of
classes `LieRing L` and `LieAlgebra k L`, and the bracket is `⁅x, y⁆`. Subalgebras, ideals,
homomorphisms, derivations and modules are Mathlib's `LieSubalgebra`, `LieIdeal`, `LieHom`,
`LieDerivation` and `LieModule`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.A9

open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {k : Type u} [Field k] {L : Type v} [LieRing L] [LieAlgebra k L]

/-! ### Lie algebras -/

/-- A Lie algebra over `k` is a vector space `L` with a bilinear bracket such that `⁅x, x⁆ = 0`
and the Jacobi identity holds.

In Lean: Mathlib's class `LieAlgebra k L` over a `LieRing L`. The two axioms are
`lalg_lie_algebra_axioms`. -/
@[book "def:lalg-lie-algebra"]
abbrev LalgLieAlgebra (k : Type u) [Field k] (L : Type v) [LieRing L] : Type (max u v) :=
  LieAlgebra k L

/-- The bracket of a Lie algebra is alternating and satisfies the Jacobi identity. -/
theorem lalg_lie_algebra_axioms (x y z : L) :
    ⁅x, x⁆ = 0 ∧ ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 :=
  ⟨lie_self x, lie_jacobi x y z⟩

/-- A Lie algebra is abelian when all its brackets vanish.

In Lean: Mathlib's class `IsLieAbelian L`. -/
@[book "def:lalg-abelian"]
abbrev LalgAbelian (L : Type v) [LieRing L] : Prop := IsLieAbelian L

/-- The structure constants of `L` in a basis `x` are the coordinates `c i j l` of the bracket
`⁅x i, x j⁆` in the basis. They give the bracket back by `lalg_structure_constants_sum`. -/
@[book "def:lalg-structure-constants"]
noncomputable def lalgStructureConstants {ι : Type w} (x : Module.Basis ι k L) (i j l : ι) : k :=
  x.repr ⁅x i, x j⁆ l

/-- The bracket of two basis vectors is the sum of the structure constants times the basis. -/
theorem lalg_structure_constants_sum {ι : Type w} [Fintype ι] (x : Module.Basis ι k L) (i j : ι) :
    ⁅x i, x j⁆ = ∑ l, lalgStructureConstants x i j l • x l :=
  (x.sum_repr ⁅x i, x j⁆).symm

/-- **Proposition (associative algebras are Lie algebras).** An associative algebra `A` over `k`
is a Lie algebra with the bracket `a b - b a`, and it is abelian exactly when `A` is commutative.

In Lean: the Lie algebra is Mathlib's instance `LieAlgebra.ofAssociativeAlgebra`. -/
@[book "prop:lalg-associative"]
theorem lalg_associative {A : Type v} [Ring A] [Algebra k A] :
    (∀ a b : A, ⁅a, b⁆ = a * b - b * a) ∧ (IsLieAbelian A ↔ ∀ a b : A, a * b = b * a) := by
  refine ⟨fun a b => Ring.lie_def a b, ?_⟩
  rw [← isMulCommutative_iff_isLieAbelian, isMulCommutative_iff]

/-! ### The classical Lie algebras -/

/-- The general linear Lie algebra `gl(V)`: the linear maps `V → V` with the commutator. -/
abbrev LalgGl (k : Type u) [Field k] (V : Type w) [AddCommGroup V] [Module k V] : Type w :=
  Module.End k V

/-- The special linear Lie algebra `sl_n`: the `n × n` matrices of trace zero. -/
abbrev lalgSl (n : Type w) [DecidableEq n] [Fintype n] (k : Type u) [Field k] :
    LieSubalgebra k (Matrix n n k) :=
  LieAlgebra.SpecialLinear.sl n k

/-- The classical Lie algebras. The general linear algebra is `LalgGl`, the special linear algebra
is `lalgSl`, and for a bilinear form `β` on `V` the orthogonal or symplectic algebra is the
subalgebra of the `x` in `gl(V)` with `β (x v) w + β v (x w) = 0`, the skew adjoint maps of `β`.

In Lean: the orthogonal and symplectic algebras are Mathlib's `skewAdjointLieSubalgebra β`, with
`β` symmetric or alternating. The membership rule is `lalg_classical_mem`. -/
@[book "def:lalg-classical"]
abbrev lalgClassical {V : Type w} [AddCommGroup V] [Module k V] (β : LinearMap.BilinForm k V) :
    LieSubalgebra k (Module.End k V) :=
  skewAdjointLieSubalgebra β

/-- A map lies in the classical algebra of `β` exactly when it is skew adjoint for `β`. -/
theorem lalg_classical_mem {V : Type w} [AddCommGroup V] [Module k V]
    (β : LinearMap.BilinForm k V) (x : Module.End k V) :
    x ∈ lalgClassical β ↔ ∀ v w, β (x v) w + β v (x w) = 0 := by
  change (∀ v w, β (x v) w = (-β) v (x w)) ↔ _
  simp only [LinearMap.neg_apply, eq_neg_iff_add_eq_zero]

/-- **Proposition (dimensions of the classical algebras).** `dim gl_n = n ^ 2`.

Partial: The dimensions of `sl_n`, `so(V, β)` and `sp(V, β)` are left out. -/
theorem lalg_classical_dimensions (n : ℕ) :
    Module.finrank k (Matrix (Fin n) (Fin n) k) = n ^ 2 := by
  simp [Module.finrank_matrix, sq]

/-- **Proposition (`so_3` is the cross product).** For `v` and `w` in `k ^ 3`, the map
`u ↦ v × u` sends `v × w` to the commutator of the maps of `v` and `w`. So `v ↦ (u ↦ v × u)` is a
homomorphism of Lie algebras from `k ^ 3` with the cross product to `gl_3`.

Partial: That the image is `so_3` and that the map is a bijection onto it is left out. -/
theorem lalg_so3_cross {R : Type u} [CommRing R] (v w : Fin 3 → R) :
    crossProduct (crossProduct v w) = ⁅crossProduct v, crossProduct w⁆ := by
  refine LinearMap.ext fun u => ?_
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    eq_sub_iff_add_eq, ← leibniz_cross]

/-! ### Subalgebras, ideals and quotients -/

/-- A Lie subalgebra is a subspace closed under the bracket.

In Lean: Mathlib's structure `LieSubalgebra k L`. -/
@[book "def:lalg-subalgebra"]
abbrev LalgSubalgebra (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L] :
    Type v :=
  LieSubalgebra k L

/-- A Lie ideal is a subspace `I` with `⁅L, I⁆ ⊆ I`.

In Lean: Mathlib's `LieIdeal k L`, a Lie submodule of `L` for the adjoint action. -/
@[book "def:lalg-ideal"]
abbrev LalgIdeal (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L] : Type v :=
  LieIdeal k L

/-- The quotient Lie algebra `L / I` with the bracket `⁅x + I, y + I⁆ = ⁅x, y⁆ + I`.

In Lean: Mathlib's quotient `L ⧸ I`, with its Lie algebra instance. The bracket rule is
`lalg_quotient_bracket`. -/
@[book "def:lalg-quotient"]
abbrev LalgQuotient (I : LieIdeal k L) : Type v := L ⧸ I

/-- The bracket of two classes is the class of the bracket. -/
theorem lalg_quotient_bracket (I : LieIdeal k L) (x y : L) :
    (LieSubmodule.Quotient.mk ⁅x, y⁆ : LalgQuotient I) =
      ⁅(LieSubmodule.Quotient.mk x : L ⧸ I), LieSubmodule.Quotient.mk y⁆ :=
  LieSubmodule.Quotient.mk_bracket I x y

/-- The center of `L` is the set of the `z` with `⁅z, x⁆ = 0` for all `x`.

In Lean: Mathlib's ideal `LieAlgebra.center k L`. Membership is `lalg_mem_center`. -/
@[book "def:lalg-center"]
abbrev lalgCenter (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L] :
    LieIdeal k L :=
  LieAlgebra.center k L

/-- An element lies in the center exactly when it brackets every element to zero. -/
theorem lalg_mem_center (z : L) : z ∈ lalgCenter k L ↔ ∀ x : L, ⁅x, z⁆ = 0 :=
  LieModule.mem_maxTrivSubmodule k L L z

/-- The derived algebra `⁅L, L⁆`, the span of all brackets.

In Lean: the bracket `⁅⊤, ⊤⁆` of Mathlib's top ideal with itself. -/
@[book "def:lalg-derived-algebra"]
abbrev lalgDerivedAlgebra (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L] :
    LieIdeal k L :=
  ⁅(⊤ : LieIdeal k L), (⊤ : LieIdeal k L)⁆

/-- A simple Lie algebra is not abelian and has no ideals but `0` and `L`.

In Lean: Mathlib's class `LieAlgebra.IsSimple k L`. -/
@[book "def:lalg-simple"]
abbrev LalgSimple (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L] : Prop :=
  LieAlgebra.IsSimple k L

/-! ### Homomorphisms -/

/-- A homomorphism of Lie algebras is a linear map that keeps the bracket.

In Lean: Mathlib's structure `L →ₗ⁅k⁆ L'`. An isomorphism is Mathlib's `L ≃ₗ⁅k⁆ L'`. -/
@[book "def:lalg-homomorphism"]
abbrev LalgHom (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L]
    (L' : Type w) [LieRing L'] [LieAlgebra k L'] : Type (max v w) :=
  L →ₗ⁅k⁆ L'

/-- **Theorem (isomorphism theorems), part 1.** For a homomorphism `φ`, the quotient by the kernel
is isomorphic to the image.

In Lean: Mathlib's `LieHom.quotKerEquivRange`.

Partial: Parts 2 to 4, on two ideals, on an ideal and a subalgebra, and on the ideals of a quotient,
are left out. -/
theorem lalg_isomorphism {L' : Type w} [LieRing L'] [LieAlgebra k L'] (φ : L →ₗ⁅k⁆ L') :
    Nonempty ((L ⧸ φ.ker) ≃ₗ⁅k⁆ φ.range) :=
  ⟨φ.quotKerEquivRange⟩

/-! ### Derivations -/

/-- A derivation of `L` is a linear map `D` with `D ⁅x, y⁆ = ⁅D x, y⁆ + ⁅x, D y⁆`.

In Lean: Mathlib's structure `LieDerivation k L L`. -/
@[book "def:lalg-derivation"]
abbrev LalgDerivation (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L] :
    Type v :=
  LieDerivation k L L

/-- **Proposition (derivations form a Lie algebra).** The derivations of `L` form a Lie algebra,
and the map to `gl(L)` keeps the bracket and is injective, so they form a subalgebra of `gl(L)`.

In Lean: the Lie algebra is Mathlib's instance on `LieDerivation k L L`, and the map is
`LieDerivation.toLinearMapLieHom`. -/
@[book "prop:lalg-der-subalgebra"]
theorem lalg_der_subalgebra :
    Function.Injective (LieDerivation.toLinearMapLieHom k L) ∧
      ∀ D₁ D₂ : LieDerivation k L L,
        LieDerivation.toLinearMapLieHom k L ⁅D₁, D₂⁆ =
          ⁅LieDerivation.toLinearMapLieHom k L D₁, LieDerivation.toLinearMapLieHom k L D₂⁆ :=
  ⟨LieDerivation.toLinearMapLieHom_injective k L, fun D₁ D₂ => LieHom.map_lie _ D₁ D₂⟩

/-- A derivation is inner when it is `ad x` for some `x`.

In Lean: Mathlib's `LieDerivation.ad k L x` is the derivation `ad x`. -/
@[book "def:lalg-inner-derivation"]
def LalgInnerDerivation (D : LieDerivation k L L) : Prop :=
  ∃ x : L, LieDerivation.ad k L x = D

/-! ### Representations and modules -/

/-- A representation of `L` on `V` is a homomorphism of Lie algebras `L → gl(V)`. -/
@[book "def:lalg-representation"]
abbrev LalgRepresentation (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L]
    (V : Type w) [AddCommGroup V] [Module k V] : Type (max v w) :=
  L →ₗ⁅k⁆ Module.End k V

/-- **Proposition (the adjoint representation).** The map `ad : L → gl(L)` is a representation,
and its kernel is the center.

In Lean: Mathlib's `LieAlgebra.ad k L` is a homomorphism of Lie algebras by its type. -/
@[book "prop:lalg-adjoint"]
theorem lalg_adjoint : (LieAlgebra.ad k L).ker = lalgCenter k L :=
  LieAlgebra.self_module_ker_eq_center k L

/-- A Lie module over `L` is a vector space `V` with a bilinear action such that
`⁅x, y⁆ v = x (y v) - y (x v)`.

In Lean: Mathlib's class `LieModule k L V` over a `LieRingModule L V`. The rule for the bracket
is the axiom `leibniz_lie` of `LieRingModule`, in the form of `lalg_module_bracket`. -/
@[book "def:lalg-module"]
abbrev LalgModule (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L]
    (V : Type w) [AddCommGroup V] [Module k V] [LieRingModule L V] : Prop :=
  LieModule k L V

/-- The bracket acts as the commutator of the actions. -/
theorem lalg_module_bracket {V : Type w} [AddCommGroup V] [LieRingModule L V] (x y : L) (v : V) :
    ⁅⁅x, y⁆, v⁆ = ⁅x, ⁅y, v⁆⁆ - ⁅y, ⁅x, v⁆⁆ :=
  lie_lie x y v

/-- An irreducible module is a nonzero module with no submodules but `0` and itself.

In Lean: Mathlib's class `LieModule.IsIrreducible k L V`. -/
@[book "def:lalg-irreducible"]
abbrev LalgIrreducible (k : Type u) [Field k] (L : Type v) [LieRing L] [LieAlgebra k L]
    (V : Type w) [AddCommGroup V] [Module k V] [LieRingModule L V] : Prop :=
  LieModule.IsIrreducible k L V

/-- **Proposition (constructions of modules).** Let `V` and `W` be modules over `L`. Each of the
following is a module over `L`.

1. A submodule `U` of `V`, and the quotient `V / U` with `x (v + U) = x v + U`.
2. The direct sum `V ⊕ W` with `x (v, w) = (x v, x w)`.
3. The dual space `V*` with `(x φ)(v) = -φ(x v)`.
4. The tensor product `V ⊗ W` with `x (v ⊗ w) = x v ⊗ w + v ⊗ x w`.

In Lean: the module structures of parts 1, 3 and 4 are Mathlib's instances. The direct sum is
`V × W`, and part 2 gives a module structure on it. The dual space is the space of the linear
maps `V →ₗ[k] k`. -/
@[book "prop:lalg-new-modules"]
theorem lalg_new_modules {V : Type w} {W : Type w} [AddCommGroup V] [Module k V]
    [LieRingModule L V] [LieModule k L V] [AddCommGroup W] [Module k W] [LieRingModule L W]
    [LieModule k L W] (U : LieSubmodule k L V) :
    (LieModule k L U ∧ (∀ (x : L) (u : U), (⁅x, u⁆ : U) = ⁅x, (u : V)⁆) ∧
      LieModule k L (V ⧸ U) ∧ ∀ (x : L) (v : V),
        ⁅x, (LieSubmodule.Quotient.mk v : V ⧸ U)⁆ = LieSubmodule.Quotient.mk ⁅x, v⁆) ∧
    (∃ _ : LieRingModule L (V × W), LieModule k L (V × W) ∧
      ∀ (x : L) (v : V) (w' : W), ⁅x, (v, w')⁆ = (⁅x, v⁆, ⁅x, w'⁆)) ∧
    (LieModule k L (V →ₗ[k] k) ∧
      ∀ (x : L) (φ : V →ₗ[k] k) (v : V), ⁅x, φ⁆ v = -φ ⁅x, v⁆) ∧
    LieModule k L (TensorProduct k V W) ∧
      ∀ (x : L) (v : V) (w' : W), ⁅x, v ⊗ₜ[k] w'⁆ = ⁅x, v⁆ ⊗ₜ w' + v ⊗ₜ ⁅x, w'⁆ := by
  refine ⟨⟨inferInstance, fun _ _ => rfl, inferInstance, fun _ _ => rfl⟩, ?_,
    ⟨inferInstance, fun _ _ _ => rfl⟩, inferInstance,
    fun x v w' => TensorProduct.LieModule.lie_tmul_right x v w'⟩
  let m : LieRingModule L (V × W) :=
    { bracket := fun x p => (⁅x, p.1⁆, ⁅x, p.2⁆)
      add_lie := fun x y p => Prod.ext (add_lie x y p.1) (add_lie x y p.2)
      lie_add := fun x p q => Prod.ext (lie_add x p.1 q.1) (lie_add x p.2 q.2)
      leibniz_lie := fun x y p => Prod.ext (leibniz_lie x y p.1) (leibniz_lie x y p.2) }
  exact ⟨m, ⟨fun t x p => Prod.ext (smul_lie t x p.1) (smul_lie t x p.2),
    fun t x p => Prod.ext (lie_smul t x p.1) (lie_smul t x p.2)⟩, fun _ _ _ => rfl⟩

end Math3.A9
