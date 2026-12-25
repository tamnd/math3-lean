/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.InvariantBasisNumber
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Combinatorics.Quiver.Basic
import Math3.Core

/-!
# A6 Chapter 1: Modules over rings

This module states and proves results of Chapter 1 of the volume A6.

* Left and right modules, the opposite ring, bimodules and modules over `ℤ/n`.
* Modules over `k[x, y]`, over a group algebra and over the Weyl algebra.
* The endomorphism ring, `End_R(R) ≅ Rᵐᵒᵖ` and `End_R(R^n) ≅ M_n(Rᵐᵒᵖ)`.
* Direct summands and idempotents.
* Representations of quivers, and the counts for one arrow.
* Invariant basis number: matrices, division rings, commutative rings, and a ring `R ≅ R^2`.

Not stated here: parts 2 and 3 of `prop:lmod-commuting-pairs`, the converse direction of
`prop:lmod-group-action`, the path algebra and `prop:lmod-quiver-modules` (Mathlib has no path
algebra of a quiver), the direct sum splitting of `prop:lmod-two-vertex`, the loops of the
algorithms `alg:lmod-submodules` and `alg:lmod-commutant`, and the vector space of countable
dimension of `prop:lmod-no-ibn`.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A6

open Module

section ZMod

/-- **Proposition (modules over the integers modulo n).** Let `n ≥ 1`. A `ℤ/n`-module is the
same thing as an abelian group `A` with `na = 0` for every `a ∈ A`. The product is
`(k + nℤ)a = ka`.

In Lean: each `ZMod n` module structure on `A` has `n • a = 0` and the product
`(k : ZMod n) • a = k • a`, and when `n • a = 0` for all `a` there is a `ZMod n` module
structure (Mathlib's `AddCommGroup.zmodModule`) whose product is `(k : ZMod n) • a = k • a`. -/
@[book "prop:lmod-zn-modules"]
theorem zn_modules_book (n : ℕ) (A : Type*) [AddCommGroup A] :
    (∀ [Module (ZMod n) A] (a : A), n • a = 0) ∧
    (∀ [Module (ZMod n) A] (k : ℤ) (a : A), (k : ZMod n) • a = k • a) ∧
    ∀ _ : ∀ a : A, n • a = 0, ∃ P : Module (ZMod n) A,
      ∀ (k : ℤ) (a : A), (letI := P; (k : ZMod n) • a) = k • a := by
  refine ⟨?_, ?_, fun h => ⟨AddCommGroup.zmodModule h, fun k a => ?_⟩⟩
  · intro _ a
    rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]
  · intro _ k a
    exact Int.cast_smul_eq_zsmul (ZMod n) k a
  · let _ := AddCommGroup.zmodModule h
    exact Int.cast_smul_eq_zsmul (ZMod n) k a

end ZMod

section CommutingPairs

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- **Proposition (modules over k[x, y]).** Let `k` be a field and `V` a vector space over `k`.
1. A `k[x, y]`-module structure on `V` is the same thing as a pair of linear maps
`X, Y : V → V` with `XY = YX`. The product is `f · v = f(X, Y)v`. 2. The submodules are the
subspaces that both `X` and `Y` map into themselves. 3. For `V = k^n`, the modules given by the
pairs `(A, B)` and `(A', B')` are isomorphic exactly when there is an invertible `P` with
`A' = PAP⁻¹` and `B' = PBP⁻¹`.

In Lean: a partial tie. For a `k[x, y]`-module `V` (as `MvPolynomial (Fin 2) k`, compatible with
the `k` structure), the actions `X` and `Y` of the two variables are `k`-linear maps with
`XY = YX`. Only this direction of part 1 is stated. -/
theorem commuting_pairs_book [Module (MvPolynomial (Fin 2) k) V]
    [IsScalarTower k (MvPolynomial (Fin 2) k) V] :
    Algebra.lsmul k k V (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) *
        Algebra.lsmul k k V (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) =
      Algebra.lsmul k k V (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) *
        Algebra.lsmul k k V (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) := by
  rw [← map_mul, ← map_mul, mul_comm]

end CommutingPairs

section Basic

/-- **Definition (left module).** Let `R` be a ring. A left module over `R`, or a left
`R`-module, is an abelian group `(M, +)` with a product `R × M → M`, written `(r, m) ↦ rm`, such
that for all `r, s ∈ R` and `m, n ∈ M`: 1. `r(m + n) = rm + rn`; 2. `(r + s)m = rm + sm`;
3. `(rs)m = r(sm)`; 4. `1m = m`.

In Lean: Mathlib's class `Module R M`. Its axioms are `smul_add`, `add_smul`, `mul_smul` and
`one_smul`. -/
@[book "def:lmod-left-module"]
abbrev LeftModuleBook (R M : Type*) [Ring R] [AddCommGroup M] := Module R M

/-- **Definition (group algebra).** Let `G` be a finite group and `k` a field. The group
algebra `k[G]` is the vector space over `k` with the basis `G`, so that its elements are the
formal sums `∑_{g ∈ G} a_g g` with `a_g ∈ k`. Its product extends the product of `G` by the
distributive laws: `(∑_g a_g g)(∑_h b_h h) = ∑_{g, h} a_g b_h gh`.

In Lean: Mathlib's `MonoidAlgebra k G`, where `single g a` is the element `a g`. On the basis,
the product is `single g a * single h b = single (g h) (a b)`
(`GroupAlgebraBook.single_mul_single`). -/
@[book "def:lmod-group-algebra"]
abbrev GroupAlgebraBook (k G : Type*) [Field k] [Group G] := MonoidAlgebra k G

theorem GroupAlgebraBook.single_mul_single {k G : Type*} [Field k] [Group G] (g h : G)
    (a b : k) :
    (MonoidAlgebra.single g a * MonoidAlgebra.single h b : GroupAlgebraBook k G) =
      MonoidAlgebra.single (g * h) (a * b) :=
  MonoidAlgebra.single_mul_single g h a b

/-- **Proposition (modules over a group algebra).** Let `G` be a finite group and `k` a field.
A left `k[G]`-module is the same thing as a vector space `V` over `k` with a homomorphism of
groups `ρ : G → GL(V)`. The two structures are related by `gv = ρ(g)v` and
`(∑ a_g g)v = ∑ a_g ρ(g)v`.

In Lean: a partial tie. A representation `ρ` gives the `k[G]`-module `ρ.asModule` on the same
space (Mathlib's `Representation.asModule`), with `g • v = ρ g v` and
`r • v = (asAlgebraHom ρ r) v`. Only the direction from the representation to the module is
stated. -/
theorem group_action_book {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) :
    (∀ (g : G) (v : V),
      ρ.asModuleEquiv.symm (ρ g v) = MonoidAlgebra.of k G g • ρ.asModuleEquiv.symm v) ∧
    ∀ (r : MonoidAlgebra k G) (x : ρ.asModule),
      ρ.asModuleEquiv (r • x) = ρ.asAlgebraHom r (ρ.asModuleEquiv x) :=
  ⟨ρ.asModuleEquiv_symm_map_rho, ρ.asModuleEquiv_map_smul⟩

end Basic

section Weyl

variable (k : Type*) [Field k]

/-- **Definition (Weyl algebra).** The Weyl algebra `A_1(k)` is the subring of
`End_k(k[x])` generated by `k`, `X` and `∂`. Its elements are the differential operators
`∑_i f_i(x) ∂^i` with polynomial coefficients, and `k[x]` is a left `A_1(k)`-module.

In Lean: the `k`-subalgebra of `Module.End k k[X]` made by `Algebra.adjoin` from the
multiplication by `X` and the derivative. -/
@[book "def:lmod-weyl-algebra"]
noncomputable def WeylAlgebraBook : Subalgebra k (Module.End k (Polynomial k)) :=
  Algebra.adjoin k {LinearMap.mulLeft k Polynomial.X, Polynomial.derivative}

/-- The relation `∂ X - X ∂ = 1` on `k[x]`. -/
theorem weyl_relation_book :
    (Polynomial.derivative : Module.End k (Polynomial k)) * LinearMap.mulLeft k Polynomial.X -
      LinearMap.mulLeft k Polynomial.X * Polynomial.derivative = 1 := by
  refine LinearMap.ext fun p => ?_
  simp [Polynomial.derivative_mul]

/-- The multiplication by `X` as an element of the Weyl algebra. -/
noncomputable def WeylAlgebraBook.x : WeylAlgebraBook k :=
  ⟨LinearMap.mulLeft k Polynomial.X, Algebra.subset_adjoin (by simp)⟩

/-- The derivative as an element of the Weyl algebra. -/
noncomputable def WeylAlgebraBook.d : WeylAlgebraBook k :=
  ⟨Polynomial.derivative, Algebra.subset_adjoin (by simp)⟩

theorem WeylAlgebraBook.d_mul_x_sub :
    WeylAlgebraBook.d k * WeylAlgebraBook.x k - WeylAlgebraBook.x k * WeylAlgebraBook.d k = 1 :=
  Subtype.ext (weyl_relation_book k)

/-- No two operators `D, Y` on a nonzero space of finite dimension over a field of
characteristic `0` have `D Y - Y D = 1`: take the trace of both sides. -/
theorem no_finite_weyl_pair_book {V : Type*} [CharZero k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Nontrivial V] (D Y : Module.End k V) : D * Y - Y * D ≠ 1 := by
  intro h
  have h1 := congrArg (LinearMap.trace k V) h
  rw [map_sub, LinearMap.trace_mul_comm k D Y, sub_self, LinearMap.trace_one] at h1
  exact (Nat.cast_ne_zero.mpr Module.finrank_pos.ne') h1.symm

/-- **Proposition (no small modules for the Weyl algebra).** Let `k` be a field of
characteristic `0`. Every nonzero left `A_1(k)`-module has infinite dimension over `k`.

In Lean: a nonzero space `V` of finite dimension over `k` has no ring map
`A_1(k) → End_k(V)`. Such a map sends `∂ X - X ∂ = 1` to `D Y - Y D = 1`, and the trace of the
two sides differs. -/
@[book "prop:lmod-weyl-no-finite"]
theorem weyl_no_finite_book {V : Type*} [CharZero k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Nontrivial V] (φ : WeylAlgebraBook k →+* Module.End k V) :
    False := by
  apply no_finite_weyl_pair_book k (φ (WeylAlgebraBook.d k)) (φ (WeylAlgebraBook.x k))
  rw [← map_mul, ← map_mul, ← map_sub, WeylAlgebraBook.d_mul_x_sub, map_one]

end Weyl

section RightModules

/-- **Definition (right module).** Let `R` be a ring. A right module over `R` is an abelian
group `M` with a product `M × R → M`, written `(m, r) ↦ mr`, such that `(m + n)r = mr + nr`,
`m(r + s) = mr + ms`, `m(rs) = (mr)s` and `m1 = m` for all `r, s ∈ R` and `m, n ∈ M`. We write
`M_R` for a right `R`-module.

In Lean: a module over the opposite ring, `Module Rᵐᵒᵖ M`, with `mr = op r • m`. This is the
convention of Mathlib. -/
@[book "def:lmod-right-module"]
abbrev RightModuleBook (R M : Type*) [Ring R] [AddCommGroup M] := Module Rᵐᵒᵖ M

/-- **Definition (opposite ring).** The opposite ring `Rᵒᵖ` of a ring `R` is the abelian group
`R` with the product `r * s = sr`.

In Lean: Mathlib's `Rᵐᵒᵖ`, with `op r * op s = op (s r)` (`OppositeRingBook.op_mul_op`). -/
@[book "def:lmod-opposite-ring"]
abbrev OppositeRingBook (R : Type*) := Rᵐᵒᵖ

theorem OppositeRingBook.op_mul_op {R : Type*} [Ring R] (r s : R) :
    (MulOpposite.op r * MulOpposite.op s : OppositeRingBook R) = MulOpposite.op (s * r) :=
  rfl

/-- The axioms of a right action of `R` on an abelian group `M`, as in the book. -/
structure RightActionBook (R M : Type*) [Ring R] [AddCommGroup M] where
  /-- The product `m r`. -/
  act : M → R → M
  add_act : ∀ m n r, act (m + n) r = act m r + act n r
  act_add : ∀ m r s, act m (r + s) = act m r + act m s
  act_mul : ∀ m r s, act m (r * s) = act (act m r) s
  act_one : ∀ m, act m 1 = m

variable {R M : Type*} [Ring R] [AddCommGroup M]

/-- A right action of `R` gives a left module over `Rᵐᵒᵖ`, with `r • m = m r.unop`. -/
@[instance_reducible]
def RightActionBook.toModule (A : RightActionBook R M) : Module Rᵐᵒᵖ M where
  smul r m := A.act m r.unop
  one_smul m := A.act_one m
  mul_smul r s m := by
    change A.act m (r * s).unop = A.act (A.act m s.unop) r.unop
    rw [MulOpposite.unop_mul, A.act_mul]
  smul_zero r := by
    change A.act 0 r.unop = 0
    simpa using A.add_act 0 0 r.unop
  smul_add r m n := A.add_act m n r.unop
  add_smul r s m := by
    change A.act m (r + s).unop = A.act m r.unop + A.act m s.unop
    rw [MulOpposite.unop_add, A.act_add]
  zero_smul m := by
    change A.act m 0 = 0
    simpa using A.act_add m 0 0

/-- A left module over `Rᵐᵒᵖ` gives a right action of `R`, with `m r = op r • m`. -/
def RightActionBook.ofModule [Module Rᵐᵒᵖ M] : RightActionBook R M where
  act m r := MulOpposite.op r • m
  add_act m n r := smul_add _ m n
  act_add m r s := by rw [MulOpposite.op_add, add_smul]
  act_mul m r s := by rw [MulOpposite.op_mul, mul_smul]
  act_one m := by rw [MulOpposite.op_one, one_smul]

/-- **Proposition (right modules are left modules over the opposite ring).** Let `M` be a right
`R`-module. Then `M` is a left `Rᵒᵖ`-module with `r · m = mr`, and every left `Rᵒᵖ`-module
arises in this way.

In Lean: a right action `A` (the structure `RightActionBook`) gives the module
`A.toModule` over `Rᵐᵒᵖ` with `op r • m = A.act m r`, and each module `P` over `Rᵐᵒᵖ` is
`(ofModule).toModule` for the right action `ofModule` made from `P`. -/
@[book "prop:lmod-right-is-left"]
theorem right_is_left_book :
    (∀ (A : RightActionBook R M) (r : R) (m : M),
      (letI := A.toModule; MulOpposite.op r • m) = A.act m r) ∧
    ∀ P : Module Rᵐᵒᵖ M,
      (letI := P; (RightActionBook.ofModule (R := R) (M := M)).toModule) = P := by
  refine ⟨fun A r m => rfl, fun P => ?_⟩
  refine Module.ext' _ _ fun r m => ?_
  change (letI := P; MulOpposite.op r.unop • m) = (letI := P; r • m)
  rw [MulOpposite.op_unop]

/-- **Definition (bimodule).** Let `R` and `S` be rings. A bimodule over `R` and `S`, or an
`(R, S)`-bimodule, is an abelian group `M` that is a left `R`-module and a right `S`-module, with
`(rm)s = r(ms)` for all `r ∈ R`, `m ∈ M` and `s ∈ S`. We write `_R M_S`.

In Lean: with `Module R M` and `Module Sᵐᵒᵖ M`, the condition is that the two actions commute,
`SMulCommClass R Sᵐᵒᵖ M`. Then `r • (op s • m) = op s • (r • m)`
(`IsBimoduleBook.smul_comm`). -/
@[book "def:lmod-bimodule"]
abbrev IsBimoduleBook (R S M : Type*) [Ring R] [Ring S] [AddCommGroup M] [Module R M]
    [Module Sᵐᵒᵖ M] : Prop :=
  SMulCommClass R Sᵐᵒᵖ M

theorem IsBimoduleBook.smul_comm {S : Type*} [Ring S] [Module R M] [Module Sᵐᵒᵖ M]
    (h : IsBimoduleBook R S M) (r : R) (s : S) (m : M) :
    r • (MulOpposite.op s • m) = MulOpposite.op s • (r • m) :=
  @SMulCommClass.smul_comm R Sᵐᵒᵖ M _ _ h r (MulOpposite.op s) m

end RightModules

section Endomorphisms

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- One step of the algorithm: the span of `N` and one element `m`. -/
def spanStepBook (N : Submodule R M) (m : M) : Submodule R M :=
  N ⊔ Submodule.span R {m}

/-- **Algorithm (submodules of a finite module).** Input: a finite abelian group `M` and maps
`g_1, …, g_s` of `M` that generate the action of the ring. Output: the list of the submodules
of `M`. 1. Start the list with the zero submodule. 2. For each submodule `N` on the list and each
element `m ∉ N`, compute the span of `N ∪ {m}`: repeat adding sums of two elements and images
`g_i(n)` until nothing new appears. 3. Add the span to the list if it is new. Stop when a pass
adds nothing.

In Lean: a partial tie. The step of the algorithm is `spanStepBook N m`, the least submodule
that holds `N` and `m`: it lies in `P` exactly when `N ≤ P` and `m ∈ P`. The loop over the list
is not stated. -/
theorem spanStepBook_le_iff (N P : Submodule R M) (m : M) :
    spanStepBook N m ≤ P ↔ N ≤ P ∧ m ∈ P := by
  simp [spanStepBook, Submodule.span_singleton_le_iff_mem]

/-- **Definition (endomorphism ring).** Let `M` be a left `R`-module. The endomorphism ring
`End_R(M)` is the set `Hom_R(M, M)` with the sum `(φ + ψ)(m) = φ(m) + ψ(m)` and the product
`φψ = φ ∘ ψ`.

In Lean: Mathlib's ring `Module.End R M`, with `(φ * ψ) m = φ (ψ m)`
(`EndRingBook.mul_apply`). -/
@[book "def:lmod-endomorphism-ring"]
abbrev EndRingBook (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] := Module.End R M

theorem EndRingBook.mul_apply (φ ψ : EndRingBook R M) (m : M) : (φ * ψ) m = φ (ψ m) :=
  rfl

/-- The linear map `X ↦ (X A_i - A_i X)_i` on the square matrices. -/
def commutantMapBook {k n ι : Type*} [Field k] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n k) : Matrix n n k →ₗ[k] (ι → Matrix n n k) :=
  LinearMap.pi fun i => LinearMap.mulRight k (A i) - LinearMap.mulLeft k (A i)

/-- **Algorithm (commutant of a list of matrices).** Input: `n × n` matrices `A_1, …, A_s`
over a field `k`. Output: a basis of `{X : XA_i = A_iX for all i}`. 1. Write `X` with `n^2`
unknown entries. Each equation `XA_i - A_iX = 0` gives `n^2` linear equations in the unknowns.
2. Put all `sn^2` equations in one matrix and bring it to reduced row echelon form. 3. Return
one basis vector of the null space for each free unknown, written as an `n × n` matrix.

In Lean: a partial tie. The matrices `X` with `X A_i = A_i X` for all `i` form the kernel of
the linear map `commutantMapBook A`. The row reduction is not stated. -/
theorem mem_ker_commutantMapBook {k n ι : Type*} [Field k] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n k) (X : Matrix n n k) :
    X ∈ LinearMap.ker (commutantMapBook A) ↔ ∀ i, X * A i = A i * X := by
  simp [commutantMapBook, funext_iff, sub_eq_zero]

/-- **Theorem (the endomorphisms of the ring).** The map `Rᵒᵖ → End_R(_R R)`, `a ↦ ρ_a` with
`ρ_a(r) = ra`, is an isomorphism of rings.

In Lean: Mathlib's `RingEquiv.moduleEndSelf`, which sends `op a` to the map `r ↦ r a`. -/
@[book "thm:lmod-end-of-r"]
theorem end_of_r_book (R : Type*) [Ring R] :
    ∃ e : Rᵐᵒᵖ ≃+* Module.End R R, ∀ a r : R, e (MulOpposite.op a) r = r * a :=
  ⟨RingEquiv.moduleEndSelf R, fun _ _ => rfl⟩

/-- **Theorem (endomorphisms of a free module).** For `n ≥ 1`,
`End_R(R^n) ≅ M_n(Rᵒᵖ)`.

In Lean: for a finite type `ι`, a ring isomorphism from `Module.End R (ι → R)` to the matrices
over `Rᵐᵒᵖ`. It is Mathlib's `endVecRingEquivMatrixEnd` followed
by `RingEquiv.moduleEndSelf` on each entry. -/
@[book "thm:lmod-end-free"]
theorem end_free_book (R ι : Type*) [Ring R] [Fintype ι] :
    Nonempty (Module.End R (ι → R) ≃+* Matrix ι ι Rᵐᵒᵖ) := by
  classical
  exact ⟨(endVecRingEquivMatrixEnd ι R R).trans (RingEquiv.moduleEndSelf R).symm.mapMatrix⟩

/-- **Theorem (summands and idempotents).** Let `M` be a left `R`-module. 1. If
`e ∈ End_R(M)` is idempotent, then `M = eM ⊕ (1 - e)M`, and `(1 - e)M = ker e`. 2. If
`M = N ⊕ K`, then the projection `e` onto `N` along `K` is an idempotent of `End_R(M)` with
`eM = N` and `ker e = K`. 3. These two constructions are inverse to each other. So the
decompositions `M = N ⊕ K` correspond one to one to the idempotents of `End_R(M)`.

In Lean: part 1 says that `range e` and `ker e` are complements and `range (1 - e) = ker e`.
Part 2 is for `N.projection K h`, Mathlib's projection onto `N` along `K`. For part 3, part 2
says that the pair of a projection is `(N, K)`, and the third conjunct says that the projection
of the pair `(range e, ker e)` is `e`. -/
@[book "thm:lmod-summands-idempotents"]
theorem summands_idempotents_book :
    (∀ e : Module.End R M, IsIdempotentElem e →
      IsCompl (LinearMap.range e) (LinearMap.ker e) ∧
        LinearMap.range (1 - e) = LinearMap.ker e) ∧
    (∀ (N K : Submodule R M) (h : IsCompl N K), IsIdempotentElem (N.projection K h) ∧
      LinearMap.range (N.projection K h) = N ∧ LinearMap.ker (N.projection K h) = K) ∧
    ∀ (e : Module.End R M) (he : IsIdempotentElem e),
      e = (LinearMap.range e).projection (LinearMap.ker e)
        (LinearMap.IsIdempotentElem.isCompl he) :=
  ⟨fun _ he => ⟨LinearMap.IsIdempotentElem.isCompl he,
      (LinearMap.IsIdempotentElem.ker_eq_range_one_sub he).symm⟩,
    fun _ _ h => ⟨Submodule.isIdempotentElem_projection h, Submodule.range_projection h,
      Submodule.ker_projection h⟩,
    fun _ he => LinearMap.IsIdempotentElem.eq_projection he⟩

end Endomorphisms

section Quivers

universe u v w t

/-- **Definition (representation of a quiver).** Let `Q` be a quiver and `k` a field. A
representation of a quiver `Q` over `k` is a choice of a vector space `V_i` for each vertex `i`
and a linear map `V_a : V_{s(a)} → V_{t(a)}` for each arrow `a`. A morphism `f : V → W` of
representations is a choice of linear maps `f_i : V_i → W_i` with `f_{t(a)} V_a = W_a f_{s(a)}`
for each arrow `a`. The dimension vector of `V` lists the numbers `dim V_i`.

In Lean: the structure `QuiverRepBook Q k` with a space `obj i` at each vertex and a linear map
`map a` at each arrow. The morphisms are `QuiverRepBook.Hom`, and the dimension vector is
`QuiverRepBook.dimVector`. -/
@[book "def:lmod-quiver-representation"]
structure QuiverRepBook (Q : Type u) [Quiver.{v} Q] (k : Type w) [Field k] where
  /-- The space at a vertex. -/
  obj : Q → Type t
  [addCommGroup : ∀ i, AddCommGroup (obj i)]
  [module : ∀ i, Module k (obj i)]
  /-- The linear map at an arrow. -/
  map : ∀ {i j : Q}, (i ⟶ j) → obj i →ₗ[k] obj j

attribute [instance] QuiverRepBook.addCommGroup QuiverRepBook.module

variable {Q : Type u} [Quiver.{v} Q] {k : Type w} [Field k]

/-- A morphism of representations of a quiver. -/
structure QuiverRepBook.Hom (V W : QuiverRepBook.{u, v, w, t} Q k) where
  /-- The linear map at a vertex. -/
  app : ∀ i, V.obj i →ₗ[k] W.obj i
  comm : ∀ {i j : Q} (a : i ⟶ j), app j ∘ₗ V.map a = W.map a ∘ₗ app i

/-- The dimension vector of a representation. -/
noncomputable def QuiverRepBook.dimVector (V : QuiverRepBook.{u, v, w, t} Q k) (i : Q) : ℕ :=
  Module.finrank k (V.obj i)

end Quivers

section TwoVertex

variable {k V₁ V₂ : Type*} [Field k] [AddCommGroup V₁] [Module k V₁] [AddCommGroup V₂]
  [Module k V₂] [FiniteDimensional k V₁] [FiniteDimensional k V₂]

/-- **Proposition (representations of one arrow).** Every representation `A : V_1 → V_2` of
`A_2` of finite dimension is a direct sum of copies of three indecomposable representations:
`S_1 = (k → 0)`, `S_2 = (0 → k)`, `P_1 = (k → k)` with the map `1`. If `A` has rank `r`, there
are `r` copies of `P_1`, `dim V_1 - r` copies of `S_1` and `dim V_2 - r` copies of `S_2`.

In Lean: a partial tie. With `r` the rank of `A`, the kernel of `A` (the part `S_1`) has
dimension `dim V_1 - r` and the cokernel (the part `S_2`) has dimension `dim V_2 - r`. The
direct sum splitting is not stated. -/
theorem two_vertex_book (A : V₁ →ₗ[k] V₂) :
    finrank k (LinearMap.ker A) = finrank k V₁ - finrank k (LinearMap.range A) ∧
      finrank k (V₂ ⧸ LinearMap.range A) = finrank k V₂ - finrank k (LinearMap.range A) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range A)
  omega

end TwoVertex

section IBN

/-- **Proposition (isomorphisms of free modules).** `R^m ≅ R^n` as left `R`-modules exactly
when there are an `m × n` matrix `A` and an `n × m` matrix `B` over `R` with `AB = I_m` and
`BA = I_n`.

In Lean: the matrices of `e` and `e.symm` under `LinearMap.toMatrixRight'` (matrices act on row
vectors from the right), and back by `Matrix.toLinearEquivRight'OfInv`. -/
@[book "prop:lmod-iso-matrices"]
theorem iso_matrices_book (R : Type*) [Ring R] (m n : ℕ) :
    Nonempty ((Fin m → R) ≃ₗ[R] (Fin n → R)) ↔
      ∃ (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R), A * B = 1 ∧ B * A = 1 := by
  constructor
  · rintro ⟨e⟩
    have h1 : (e.symm : (Fin n → R) →ₗ[R] Fin m → R) ∘ₗ (e : (Fin m → R) →ₗ[R] Fin n → R) =
        LinearMap.id := LinearMap.ext e.symm_apply_apply
    have h2 : (e : (Fin m → R) →ₗ[R] Fin n → R) ∘ₗ (e.symm : (Fin n → R) →ₗ[R] Fin m → R) =
        LinearMap.id := LinearMap.ext e.apply_symm_apply
    refine ⟨LinearMap.toMatrixRight' (e : (Fin m → R) →ₗ[R] Fin n → R),
      LinearMap.toMatrixRight' (e.symm : (Fin n → R) →ₗ[R] Fin m → R), ?_, ?_⟩
    · rw [← LinearMap.toMatrixRight'_comp, h1, LinearMap.toMatrixRight'_id]
    · rw [← LinearMap.toMatrixRight'_comp, h2, LinearMap.toMatrixRight'_id]
  · rintro ⟨A, B, hAB, hBA⟩
    exact ⟨Matrix.toLinearEquivRight'OfInv hBA hAB⟩

/-- **Definition (invariant basis number).** A ring `R` has invariant basis number if
`R^m ≅ R^n` as left `R`-modules only when `m = n`.

In Lean: `HasIBNBook R`, which is Mathlib's class `InvariantBasisNumber R`
(`hasIBNBook_iff`). -/
@[book "def:lmod-ibn"]
def HasIBNBook (R : Type*) [Ring R] : Prop :=
  ∀ m n : ℕ, Nonempty ((Fin m → R) ≃ₗ[R] (Fin n → R)) → m = n

theorem hasIBNBook_iff (R : Type*) [Ring R] : HasIBNBook R ↔ InvariantBasisNumber R :=
  ⟨fun h => ⟨fun e => h _ _ ⟨e⟩⟩, fun _ _ _ ⟨e⟩ => eq_of_fin_equiv R e⟩

/-- **Theorem (a map to a division ring gives invariant basis number).** Let `R` be a ring and
let `φ : R → D` be a ring homomorphism to a division ring `D`. Then `R` has invariant basis
number.

In Lean: map the matrices `A`, `B` with `AB = 1` and `BA = 1` along `φ`, and use the invariant
basis number of `D` (`invariantBasisNumber_iff_matrix`). -/
@[book "thm:lmod-ibn-division"]
theorem ibn_division_book {R D : Type*} [Ring R] [DivisionRing D] (φ : R →+* D) :
    InvariantBasisNumber R := by
  rw [invariantBasisNumber_iff_matrix]
  intro n m f g hfg hgf
  have h1 : f.map φ * g.map φ = 1 := by
    rw [← Matrix.map_mul, hfg, Matrix.map_one φ φ.map_zero φ.map_one]
  have h2 : g.map φ * f.map φ = 1 := by
    rw [← Matrix.map_mul, hgf, Matrix.map_one φ φ.map_zero φ.map_one]
  simpa using Matrix.square_of_invertible _ _ h1 h2

/-- **Corollary (commutative rings).** Every nonzero commutative ring has invariant basis
number.

In Lean: Mathlib's instance `invariantBasisNumber_of_nontrivial_of_commRing`. -/
@[book "cor:lmod-ibn-commutative"]
theorem ibn_commutative_book (R : Type*) [CommRing R] [Nontrivial R] :
    InvariantBasisNumber R :=
  invariantBasisNumber_of_nontrivial_of_commRing

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- For `e : V ≃ V × V`, the ring `End_k(V)` is isomorphic as a left module over itself to its
square: `f ↦ (f e⁻¹ ι_1, f e⁻¹ ι_2)`. -/
def noIbnEquivBook (e : V ≃ₗ[k] V × V) :
    Module.End k V ≃ₗ[Module.End k V] Module.End k V × Module.End k V where
  toFun f := (f ∘ₗ (e.symm : V × V →ₗ[k] V) ∘ₗ LinearMap.inl k V V,
    f ∘ₗ (e.symm : V × V →ₗ[k] V) ∘ₗ LinearMap.inr k V V)
  invFun p := p.1 ∘ₗ LinearMap.fst k V V ∘ₗ (e : V →ₗ[k] V × V) +
    p.2 ∘ₗ LinearMap.snd k V V ∘ₗ (e : V →ₗ[k] V × V)
  map_add' f g := Prod.ext (LinearMap.add_comp ..) (LinearMap.add_comp ..)
  map_smul' g f := rfl
  left_inv f := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.inl_apply,
      LinearMap.inr_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearEquiv.coe_coe]
    rw [← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta,
      LinearEquiv.symm_apply_apply]
  right_inv p := by
    refine Prod.ext (LinearMap.ext fun v => ?_) (LinearMap.ext fun v => ?_) <;> simp

/-- **Proposition (a ring without invariant basis number).** Let `R = End_k(V)` for a vector
space `V` of countable dimension. Then `R ≅ R^2` as left `R`-modules, and `R^m ≅ R^n` for all
`m, n ≥ 1`.

In Lean: for a space `V` with a linear equivalence `V ≃ V × V`, the ring `R = End_k(V)` is
isomorphic to `R × R` as a left `R`-module (`noIbnEquivBook`).

Partial: The step from countable dimension to `V ≃ V × V` and the case of all `m, n` are left
out. -/
@[book "prop:lmod-no-ibn"]
theorem no_ibn_book (e : V ≃ₗ[k] V × V) :
    Nonempty (Module.End k V ≃ₗ[Module.End k V] Module.End k V × Module.End k V) :=
  ⟨noIbnEquivBook e⟩

end IBN

end Math3.A6
