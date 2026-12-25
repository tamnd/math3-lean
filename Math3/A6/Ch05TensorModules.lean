/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.GCD
import Math3.Core

/-!
# A6 Chapter 5: Tensor products of modules

This module states and proves results of Chapter 5 of the volume A6.

* Balanced maps, the tensor product and its universal property, the module and bimodule
  structures, and the units `R ⊗ N ≅ N` and `M ⊗ R ≅ M`.
* The groups `Z/m ⊗ Z/n ≅ Z/gcd(m, n)` and `Q ⊗ T = 0` for a torsion group `T`.
* `R/I ⊗ M ≅ M/IM`, right exactness, direct sums and free modules.
* Extension of scalars, algebras, the tensor product of algebras, matrix algebras and
  `C ⊗_R C ≅ C × C`.

Not stated here: the tensor product over a noncommutative ring (Mathlib builds `M ⊗[R] N` over
a commutative ring), item 2 of `thm:tnsm-universal`, item 2 of `prop:tnsm-bimodule`, the merge
of the gcds into invariant factors in `alg:tnsm-groups`, and the rows of the chapter that the
sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A6

open Function TensorProduct

section Balanced

/-- **Definition (balanced map).** Let `R` be a ring, `M` a right `R`-module, `N` a left
`R`-module and `A` an abelian group. A map `β : M × N → A` is a balanced map when
`β(m + m', n) = β(m, n) + β(m', n)`, `β(m, n + n') = β(m, n) + β(m, n')` and
`β(m r, n) = β(m, r n)`.

In Lean: the right module `M` is a module over the opposite ring `Rᵐᵒᵖ`, and `m r` is
`op r • m`. -/
@[book "def:tnsm-balanced-map"]
structure BalancedMapBook (R M N A : Type*) [Ring R] [AddCommGroup M] [Module Rᵐᵒᵖ M]
    [AddCommGroup N] [Module R N] [AddCommGroup A] where
  /-- The map `β`. -/
  toFun : M → N → A
  /-- Rule 1. -/
  add_left : ∀ m m' n, toFun (m + m') n = toFun m n + toFun m' n
  /-- Rule 2. -/
  add_right : ∀ m n n', toFun m (n + n') = toFun m n + toFun m n'
  /-- Rule 3. -/
  smul_mid : ∀ (r : R) m n, toFun (MulOpposite.op r • m) n = toFun m (r • n)

end Balanced

section Commutative

variable (R : Type*) [CommRing R] (M N P : Type*) [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- **Definition (tensor product of modules).** The tensor product `M ⊗_R N` is the free
abelian group on `M × N` modulo the relations of a balanced map. The class of `(m, n)` is
`m ⊗ n`.

In Lean: the Mathlib type `M ⊗[R] N`, over a commutative ring `R`.

Partial: Rings that are not commutative are left out. -/
@[book "def:tnsm-tensor-product"]
abbrev TensorProductBook : Type _ := M ⊗[R] N

variable {R M N P}

/-- **Theorem (universal property).** For each balanced map `β : M × N → A` there is exactly one
homomorphism `β' : M ⊗_R N → A` with `β'(m ⊗ n) = β(m, n)`.

In Lean: over a commutative ring and for bilinear maps: `TensorProduct.lift` and
`TensorProduct.ext'`.

Partial: Rings that are not commutative are left out, and so is item 2, the uniqueness of the
tensor product up to isomorphism. -/
@[book "thm:tnsm-universal"]
theorem universal_book (f : M →ₗ[R] N →ₗ[R] P) :
    ∃! g : M ⊗[R] N →ₗ[R] P, ∀ m n, g (m ⊗ₜ n) = f m n :=
  ⟨lift f, fun m n => lift.tmul m n,
    fun g hg => ext' fun m n => by rw [hg, lift.tmul]⟩

/-- **Proposition.** Let `R` be commutative. Then `M ⊗_R N` is an `R`-module with
`r(m ⊗ n) = (r m) ⊗ n = m ⊗ (r n)`. The tensor map is bilinear, and for each bilinear map
`β : M × N → P` the map `β'` is linear.

In Lean: the scalar rules, and each bilinear map is `g` after `TensorProduct.mk` for exactly
one linear map `g`. -/
@[book "prop:tnsm-commutative"]
theorem commutative_book :
    (∀ (r : R) (m : M) (n : N), (r • m) ⊗ₜ[R] n = m ⊗ₜ[R] (r • n) ∧
      r • (m ⊗ₜ[R] n) = (r • m) ⊗ₜ[R] n) ∧
    ∀ f : M →ₗ[R] N →ₗ[R] P, ∃! g : M ⊗[R] N →ₗ[R] P, (mk R M N).compr₂ g = f :=
  ⟨fun r m n => ⟨smul_tmul r m n, smul_tmul' r m n⟩,
    fun f => ⟨lift f, LinearMap.ext₂ fun m n => by simp,
      fun g hg => by rw [← hg, lift_mk_compr₂]⟩⟩

/-- **Proposition.** Let `M` be an `(S, R)`-bimodule and `N` a left `R`-module. Then
`M ⊗_R N` is a left `S`-module with `s(m ⊗ n) = (s m) ⊗ n`.

In Lean: over a commutative ring `R`, by the Mathlib instance `TensorProduct.leftModule`.

Partial: Rings `R` that are not commutative and item 2, the right module, are left out. -/
@[book "prop:tnsm-bimodule"]
theorem bimodule_book {S : Type*} [Semiring S] [Module S M] [SMulCommClass R S M] (s : S)
    (m : M) (n : N) : s • (m ⊗ₜ[R] n) = (s • m) ⊗ₜ[R] n :=
  smul_tmul' s m n

/-- **Proposition.** The map `r ⊗ n ↦ r n` is an isomorphism `R ⊗_R N ≅ N`, with inverse
`n ↦ 1 ⊗ n`. In the same way `M ⊗_R R ≅ M`.

In Lean: over a commutative ring `R`, by `TensorProduct.lid` and `TensorProduct.rid`.

Partial: Rings that are not commutative are left out. -/
@[book "prop:tnsm-unit"]
theorem unit_book :
    (∀ (r : R) (n : N), TensorProduct.lid R N (r ⊗ₜ n) = r • n) ∧
    (∀ n : N, (TensorProduct.lid R N).symm n = 1 ⊗ₜ n) ∧
    ∀ (m : M) (r : R), TensorProduct.rid R M (m ⊗ₜ r) = r • m :=
  ⟨fun r n => by simp, fun n => by simp, fun m r => by simp⟩

end Commutative

section Groups

variable (m n : ℕ)

/-- The map `a ⊗ b ↦ a b mod gcd(m, n)`. -/
noncomputable def gcdMapBook : ZMod m ⊗[ℤ] ZMod n →+ ZMod (Nat.gcd m n) :=
  liftAddHom ((AddMonoidHom.mul.comp
      (ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (Nat.gcd m n))).toAddMonoidHom).compl₂
      (ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (Nat.gcd m n))).toAddMonoidHom)
    (fun c a b => by
      change ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (Nat.gcd m n)) (c • a) *
          ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (Nat.gcd m n)) b =
        ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (Nat.gcd m n)) a *
          ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (Nat.gcd m n)) (c • b)
      rw [map_zsmul, map_zsmul, smul_mul_assoc, mul_smul_comm])

/-- `gcd(m, n) (1 ⊗ 1) = 0` in `Z/m ⊗ Z/n`. -/
theorem gcd_smul_book : ((Nat.gcd m n : ℕ) : ℤ) • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) = 0 := by
  have h1 : ((m : ℕ) : ℤ) • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) = 0 := by
    rw [smul_tmul', zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_self, zero_tmul]
  have h2 : ((n : ℕ) : ℤ) • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) = 0 := by
    rw [← tmul_smul, zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_self, tmul_zero]
  rw [Nat.gcd_eq_gcd_ab, add_smul, mul_smul, mul_smul, smul_comm ((m : ℕ) : ℤ),
    smul_comm ((n : ℕ) : ℤ), h1, h2]
  simp only [smul_zero, add_zero]

/-- The map `k mod gcd(m, n) ↦ k (1 ⊗ 1)`. -/
noncomputable def gcdInvBook : ZMod (Nat.gcd m n) →+ ZMod m ⊗[ℤ] ZMod n :=
  ZMod.lift (Nat.gcd m n) ⟨zmultiplesHom _ ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)),
    by rw [zmultiplesHom_apply]; exact gcd_smul_book m n⟩

theorem gcdMapBook_tmul (i j : ℤ) :
    gcdMapBook m n ((i : ZMod m) ⊗ₜ[ℤ] (j : ZMod n)) = ((i * j : ℤ) : ZMod (Nat.gcd m n)) := by
  rw [gcdMapBook, liftAddHom_tmul]
  change ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod (Nat.gcd m n)) (i : ZMod m) *
      ZMod.castHom (Nat.gcd_dvd_right m n) (ZMod (Nat.gcd m n)) (j : ZMod n) = _
  rw [ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_intCast (Nat.gcd_dvd_left m n),
    ZMod.cast_intCast (Nat.gcd_dvd_right m n), Int.cast_mul]

theorem gcdInvBook_intCast (k : ℤ) :
    gcdInvBook m n (k : ZMod (Nat.gcd m n)) = k • ((1 : ZMod m) ⊗ₜ[ℤ] (1 : ZMod n)) := by
  rw [gcdInvBook, ZMod.lift_coe, zmultiplesHom_apply]

theorem gcdInvBook_gcdMapBook (x : ZMod m ⊗[ℤ] ZMod n) : gcdInvBook m n (gcdMapBook m n x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨i, rfl⟩ := ZMod.intCast_surjective a
    obtain ⟨j, rfl⟩ := ZMod.intCast_surjective b
    rw [gcdMapBook_tmul, gcdInvBook_intCast, mul_smul, ← tmul_smul, smul_tmul', zsmul_eq_mul,
      mul_one, zsmul_eq_mul, mul_one]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem gcdMapBook_gcdInvBook (x : ZMod (Nat.gcd m n)) : gcdMapBook m n (gcdInvBook m n x) = x := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  rw [gcdInvBook_intCast, map_zsmul, ← Int.cast_one (R := ZMod m), ← Int.cast_one (R := ZMod n),
    gcdMapBook_tmul, mul_one, zsmul_eq_mul, Int.cast_one, mul_one]

/-- The isomorphism of groups `Z/m ⊗ Z/n ≅ Z/gcd(m, n)`. -/
noncomputable def gcdEquivBook : ZMod m ⊗[ℤ] ZMod n ≃+ ZMod (Nat.gcd m n) where
  toFun := gcdMapBook m n
  invFun := gcdInvBook m n
  left_inv := gcdInvBook_gcdMapBook m n
  right_inv := gcdMapBook_gcdInvBook m n
  map_add' := map_add (gcdMapBook m n)

/-- **Proposition.** Let `d = gcd(m, n)`. Then `Z/m ⊗ Z/n ≅ Z/d` by `a ⊗ b ↦ a b mod d`. In
particular `Z/m ⊗ Z/n = 0` when `m` and `n` are coprime.

In Lean: the isomorphism of groups `gcdEquivBook`, for all `m` and `n`. -/
@[book "prop:tnsm-cyclic-groups"]
theorem cyclic_groups_book :
    (∀ i j : ℤ, gcdEquivBook m n ((i : ZMod m) ⊗ₜ[ℤ] (j : ZMod n)) =
      ((i * j : ℤ) : ZMod (Nat.gcd m n))) ∧
    (Nat.Coprime m n → Subsingleton (ZMod m ⊗[ℤ] ZMod n)) := by
  refine ⟨gcdMapBook_tmul m n, fun h => ?_⟩
  have : Subsingleton (ZMod (Nat.gcd m n)) := by
    rw [Nat.Coprime.gcd_eq_one h]
    infer_instance
  exact (gcdEquivBook m n).toEquiv.subsingleton_congr.mpr this

/-- **Algorithm (tensor product of finite abelian groups).** From the invariant factors
`a_i` of `A` and `b_j` of `B`, take the gcds `gcd(a_i, b_j)` and merge them into the invariant
factors of `A ⊗ B`.

In Lean: partial. Only the gcd step `Z/a ⊗ Z/b ≅ Z/gcd(a, b)`, not the merge into invariant
factors. -/
theorem groups_step_book (a b : ℕ) :
    Nonempty (ZMod a ⊗[ℤ] ZMod b ≃+ ZMod (Nat.gcd a b)) :=
  ⟨gcdEquivBook a b⟩

/-- **Proposition.** Let `T` be a torsion abelian group. Then `Q ⊗ T = 0`.

In Lean: each element of `ℚ ⊗[ℤ] T` is zero. -/
@[book "prop:tnsm-q-torsion"]
theorem q_torsion_book {T : Type*} [AddCommGroup T]
    (hT : ∀ t : T, ∃ k : ℤ, k ≠ 0 ∧ k • t = 0) (x : ℚ ⊗[ℤ] T) : x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul q t =>
    obtain ⟨k, hk, ht⟩ := hT t
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    have hq : q = k • (q / k) := by
      rw [zsmul_eq_mul, mul_div_cancel₀ q hk']
    rw [hq, smul_tmul, ht, tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

end Groups

section Exactness

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- **Theorem.** Let `I` be an ideal and `M` a left `R`-module. Then `R/I ⊗_R M ≅ M/IM` by
`(r + I) ⊗ m ↦ r m + IM`.

In Lean: over a commutative ring `R`, by `quotTensorEquivQuotSMul`.

Partial: Rings that are not commutative are left out. -/
@[book "thm:tnsm-quotient"]
theorem quotient_book (I : Ideal R) :
    ∃ e : (R ⧸ I) ⊗[R] M ≃ₗ[R] M ⧸ (I • ⊤ : Submodule R M), ∀ (r : R) (x : M),
      e (Ideal.Quotient.mk I r ⊗ₜ x) = Submodule.Quotient.mk (r • x) :=
  ⟨quotTensorEquivQuotSMul M I, quotTensorEquivQuotSMul_mk_tmul I⟩

/-- **Theorem (right exactness).** If `M' → M → M'' → 0` is exact, then
`M' ⊗ N → M ⊗ N → M'' ⊗ N → 0` is exact.

In Lean: over a commutative ring `R`, by `rTensor_exact` and `LinearMap.rTensor_surjective`.

Partial: Rings that are not commutative are left out. -/
@[book "thm:tnsm-right-exact"]
theorem right_exact_book {M' M'' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup M'']
    [Module R M''] {f : M' →ₗ[R] M} {g : M →ₗ[R] M''} (hfg : Exact f g) (hg : Surjective g) :
    Exact (f.rTensor N) (g.rTensor N) ∧ Surjective (g.rTensor N) :=
  ⟨rTensor_exact N hfg hg, LinearMap.rTensor_surjective N hg⟩

/-- **Proposition.** `(⨁ M_i) ⊗_R N ≅ ⨁ (M_i ⊗_R N)` by `(m_i) ⊗ n ↦ (m_i ⊗ n)`.

In Lean: over a commutative ring `R`, by `TensorProduct.directSumLeft`.

Partial: Rings that are not commutative are left out. -/
@[book "prop:tnsm-direct-sums"]
theorem direct_sums_book {ι : Type*} [DecidableEq ι] (A : ι → Type*) [∀ i, AddCommGroup (A i)]
    [∀ i, Module R (A i)] :
    ∃ e : (DirectSum ι A) ⊗[R] N ≃ₗ[R] DirectSum ι (fun i => A i ⊗[R] N),
      ∀ i (x : A i) (y : N), e (DirectSum.lof R ι A i x ⊗ₜ y) =
        DirectSum.lof R ι (fun i => A i ⊗[R] N) i (x ⊗ₜ y) :=
  ⟨directSumLeft R R A N, fun i x y => by rw [directSumLeft_tmul_lof]⟩

/-- **Theorem.** `R^n ⊗_R M ≅ M^n`. For free `E` and `F` with bases `(e_i)` and `(f_j)`, the
tensors `e_i ⊗ f_j` are a basis of `E ⊗_R F`.

In Lean: over a commutative ring `R`. Mathlib puts `R^n` on the right: `M ⊗[R] R^n ≅ M^n` by
`TensorProduct.piScalarRight`, and the basis is `Module.Basis.tensorProduct`.

Partial: Rings that are not commutative are left out. -/
@[book "thm:tnsm-free"]
theorem free_book (n : ℕ) {ι κ E F : Type*} [AddCommGroup E] [Module R E] [AddCommGroup F]
    [Module R F] (b : Module.Basis ι R E) (c : Module.Basis κ R F) :
    Nonempty (M ⊗[R] (Fin n → R) ≃ₗ[R] (Fin n → M)) ∧
    ∃ d : Module.Basis (ι × κ) R (E ⊗[R] F), ∀ i j, d (i, j) = b i ⊗ₜ c j :=
  ⟨⟨piScalarRight R R M (Fin n)⟩, b.tensorProduct c, fun i j => b.tensorProduct_apply c i j⟩

end Exactness

section Algebras

/-- **Definition (extension of scalars).** For `R → S` a map of commutative rings and an
`R`-module `M`, the `S`-module `S ⊗_R M` with `s'(s ⊗ m) = s' s ⊗ m` is the extension of
scalars of `M`.

In Lean: the type `S ⊗[R] M` with its Mathlib `S`-module structure. -/
@[book "def:tnsm-extension-of-scalars"]
abbrev ExtendScalarsBook (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] : Type _ := S ⊗[R] M

/-- **Definition (algebra over a ring).** Let `R` be commutative. An `R`-algebra is a ring `A`
with a ring map `ι : R → A` whose image lies in the centre: `ι(r) a = a ι(r)`.

In Lean: the condition on `ι`. The Mathlib class `Algebra R A` stores such a map,
`algebraMap R A`, see `isAlgebraBook_algebraMap`. -/
@[book "def:tnsm-algebra"]
def IsAlgebraBook (R A : Type*) [CommRing R] [Ring A] (ι : R →+* A) : Prop :=
  ∀ (r : R) (a : A), ι r * a = a * ι r

theorem isAlgebraBook_algebraMap (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    IsAlgebraBook R A (algebraMap R A) :=
  Algebra.commutes

variable {R : Type*} [CommRing R]

/-- **Theorem (tensor product of algebras).** Let `A` and `B` be `R`-algebras. There is exactly
one bilinear product with `(a ⊗ b)(a' ⊗ b') = a a' ⊗ b b'`, and it makes `A ⊗_R B` an
`R`-algebra with identity `1 ⊗ 1`. The maps `a ↦ a ⊗ 1` and `b ↦ 1 ⊗ b` are algebra maps with
commuting images. For commutative `C` and algebra maps `f : A → C` and `g : B → C` there is
exactly one algebra map `h` with `h(a ⊗ b) = f(a) g(b)`.

In Lean: the Mathlib algebra `A ⊗[R] B`, `includeLeft`, `includeRight` and `productMap`. A
bilinear product is a linear map `μ : A ⊗ B → (A ⊗ B → A ⊗ B)`, and it equals the product
`LinearMap.mul` of the algebra. The commutative case is `algebra_comm_book`. -/
@[book "thm:tnsm-algebra"]
theorem algebra_book {A B C : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B] [CommRing C]
    [Algebra R C] (f : A →ₐ[R] C) (g : B →ₐ[R] C) :
    (∀ (a a' : A) (b b' : B), (a ⊗ₜ[R] b) * (a' ⊗ₜ[R] b') = (a * a') ⊗ₜ (b * b')) ∧
    (1 : A ⊗[R] B) = 1 ⊗ₜ 1 ∧
    (∀ a : A, (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B) a = a ⊗ₜ 1) ∧
    (∀ b : B, (Algebra.TensorProduct.includeRight : B →ₐ[R] A ⊗[R] B) b = 1 ⊗ₜ b) ∧
    (∀ (a : A) (b : B), Commute (a ⊗ₜ[R] (1 : B)) ((1 : A) ⊗ₜ[R] b)) ∧
    (∀ μ : A ⊗[R] B →ₗ[R] A ⊗[R] B →ₗ[R] A ⊗[R] B,
      (∀ (a a' : A) (b b' : B), μ (a ⊗ₜ b) (a' ⊗ₜ b') = (a * a') ⊗ₜ (b * b')) →
        μ = LinearMap.mul R (A ⊗[R] B)) ∧
    ∃! h : A ⊗[R] B →ₐ[R] C, ∀ a b, h (a ⊗ₜ b) = f a * g b := by
  refine ⟨Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    fun a b => ?_, fun μ hμ => ?_, Algebra.TensorProduct.productMap f g,
    Algebra.TensorProduct.productMap_apply_tmul f g, fun h hh => ?_⟩
  · change (a ⊗ₜ[R] (1 : B)) * ((1 : A) ⊗ₜ[R] b) = ((1 : A) ⊗ₜ[R] b) * (a ⊗ₜ[R] (1 : B))
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · exact TensorProduct.ext' fun a b => TensorProduct.ext' fun a' b' => by
      rw [hμ, LinearMap.mul_apply', Algebra.TensorProduct.tmul_mul_tmul]
  · exact Algebra.TensorProduct.ext' fun a b => by
      rw [hh, Algebra.TensorProduct.productMap_apply_tmul]

/-- **Theorem (tensor product of algebras), the commutative case.** If `A` and `B` are
commutative, so is `A ⊗_R B`. -/
@[book "thm:tnsm-algebra"]
theorem algebra_comm_book {A B : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    (x y : A ⊗[R] B) : x * y = y * x :=
  mul_comm x y

/-- **Proposition.** `M_m(k) ⊗_k M_n(k) ≅ M_mn(k)` as `k`-algebras, by the Kronecker product.

In Lean: `Matrix.kroneckerAlgEquiv`, over a commutative ring. -/
@[book "prop:tnsm-matrix-algebras"]
theorem matrix_algebras_book (m n : Type*) [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] :
    ∃ e : (Matrix m m R ⊗[R] Matrix n n R) ≃ₐ[R] Matrix (m × n) (m × n) R,
      ∀ A B, e (A ⊗ₜ B) = Matrix.kronecker A B :=
  ⟨Matrix.kroneckerAlgEquiv m n R, fun _ _ => rfl⟩

open Complex ComplexConjugate

/-- The algebra map `z ⊗ w ↦ (z w, z conj w)`. -/
noncomputable def ccMapBook : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ × ℂ :=
  Algebra.TensorProduct.productMap ((AlgHom.id ℝ ℂ).prod (AlgHom.id ℝ ℂ))
    ((AlgHom.id ℝ ℂ).prod conjAe.toAlgHom)

theorem ccMapBook_tmul (z w : ℂ) : ccMapBook (z ⊗ₜ w) = (z * w, z * conj w) := by
  simp [ccMapBook, Algebra.TensorProduct.productMap_apply_tmul]

theorem ccMapBook_surjective : Surjective ccMapBook := by
  intro p
  refine ⟨(p.1 / 2) ⊗ₜ 1 - (p.1 / 2 * I) ⊗ₜ I + (p.2 / 2) ⊗ₜ 1 + (p.2 / 2 * I) ⊗ₜ I, ?_⟩
  simp only [map_add, map_sub, ccMapBook_tmul]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sub]
    linear_combination (p.2 / 2 - p.1 / 2) * I_mul_I
  · simp only [Prod.snd_add, Prod.snd_sub, map_one, conj_I]
    linear_combination (p.1 / 2 - p.2 / 2) * I_mul_I

/-- The element `e_1 = (1 ⊗ 1 - i ⊗ i) / 2`. -/
noncomputable def ccE1Book : ℂ ⊗[ℝ] ℂ := (1 / 2 : ℝ) • ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) - I ⊗ₜ I)

/-- The element `e_2 = (1 ⊗ 1 + i ⊗ i) / 2`. -/
noncomputable def ccE2Book : ℂ ⊗[ℝ] ℂ := (1 / 2 : ℝ) • ((1 : ℂ) ⊗ₜ[ℝ] (1 : ℂ) + I ⊗ₜ I)

theorem ccMapBook_e1 : ccMapBook ccE1Book = (1, 0) := by
  norm_num [ccE1Book, ccMapBook_tmul, Prod.ext_iff]

theorem ccMapBook_e2 : ccMapBook ccE2Book = (0, 1) := by
  norm_num [ccE2Book, ccMapBook_tmul, Prod.ext_iff]

/-- **Proposition.** The map `ψ : C ⊗_R C → C × C` with `ψ(z ⊗ w) = (z w, z conj w)` is an
isomorphism of `R`-algebras. The elements `e_1 = (1 ⊗ 1 - i ⊗ i) / 2` and
`e_2 = (1 ⊗ 1 + i ⊗ i) / 2` are idempotents with `e_1 + e_2 = 1 ⊗ 1` and `e_1 e_2 = 0`, and
`ψ(e_1) = (1, 0)`, `ψ(e_2) = (0, 1)`.

In Lean: `ψ` is `ccMapBook`. It is onto, and so one to one by the count
`dim (C ⊗ C) = 4 = dim (C × C)`. -/
@[book "prop:tnsm-cc"]
theorem cc_book : ∃ e : ℂ ⊗[ℝ] ℂ ≃ₐ[ℝ] ℂ × ℂ, (∀ z w, e (z ⊗ₜ w) = (z * w, z * conj w)) ∧
    e ccE1Book = (1, 0) ∧ e ccE2Book = (0, 1) ∧ ccE1Book + ccE2Book = 1 ∧
    IsIdempotentElem ccE1Book ∧ IsIdempotentElem ccE2Book ∧ ccE1Book * ccE2Book = 0 := by
  have hrank : Module.finrank ℝ (ℂ ⊗[ℝ] ℂ) = Module.finrank ℝ (ℂ × ℂ) := by
    rw [Module.finrank_tensorProduct, Module.finrank_prod, finrank_real_complex]
  have hinj : Injective ccMapBook :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
      (f := ccMapBook.toLinearMap)).mpr ccMapBook_surjective
  refine ⟨AlgEquiv.ofBijective ccMapBook ⟨hinj, ccMapBook_surjective⟩, ccMapBook_tmul,
    ccMapBook_e1, ccMapBook_e2, hinj ?_, hinj ?_, hinj ?_, hinj ?_⟩
  · rw [map_add, ccMapBook_e1, ccMapBook_e2, map_one]
    exact Prod.ext (by simp) (by simp)
  · rw [map_mul, ccMapBook_e1]
    exact Prod.ext (by simp) (by simp)
  · rw [map_mul, ccMapBook_e2]
    exact Prod.ext (by simp) (by simp)
  · rw [map_mul, ccMapBook_e1, ccMapBook_e2, map_zero]
    exact Prod.ext (by simp) (by simp)

end Algebras

end Math3.A6
