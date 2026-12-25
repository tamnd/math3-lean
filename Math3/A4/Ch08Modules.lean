/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Math3.A4.Ch01RingsIdeals

/-!
# A4 Chapter 8: Modules and Homomorphisms

The statements of Chapter 8 of A4 Rings. A module is `Module R M` of Mathlib over an abelian group,
a homomorphism is `M →ₗ[R] N`, a submodule is `Submodule R M` and the quotient is `M ⧸ N`. A free
module is `Module.Free R M`, and the splitting lemma is `Function.Exact.split_tfae`.

The statements `prop:modh-hom-cyclic`, `prop:modh-operator-presentation` and
`prop:modh-quotient-order` are not stated here.
-/

namespace Math3.A4

open Function Matrix

section Basic

variable (R : Type*) [CommRing R]

/-- An `R`-module is an abelian group `M` with a product `R × M → M` that is `Module R M`. -/
@[book "def:modh-module"]
abbrev RModule (M : Type*) [AddCommGroup M] : Type _ :=
  Module R M

variable {R} {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- The four axioms of a module. -/
theorem module_axioms (r s : R) (m n : M) :
    r • (m + n) = r • m + r • n ∧ (r + s) • m = r • m + s • m ∧ (r * s) • m = r • s • m ∧
      (1 : R) • m = m :=
  ⟨smul_add r m n, add_smul r s m, mul_smul r s m, one_smul R m⟩

/-- In a module, `0m = 0`, `r0 = 0`, `(-r)m = -(rm)` and `(-1)m = -m`. -/
@[book "prop:modh-signs"]
theorem signs (r : R) (m : M) :
    (0 : R) • m = 0 ∧ r • (0 : M) = 0 ∧ (-r) • m = -(r • m) ∧ (-1 : R) • m = -m :=
  ⟨zero_smul R m, smul_zero r, neg_smul r m, neg_one_smul R m⟩

/-- Every abelian group is a `ℤ`-module, and the `ℤ`-module structure is unique. -/
@[book "prop:modh-abelian-z"]
theorem abelian_z (A : Type*) [AddCommGroup A] : Nonempty (Unique (Module ℤ A)) :=
  ⟨AddCommGroup.uniqueIntModule⟩

variable (R) in
/-- A module homomorphism is an `R`-linear map `M →ₗ[R] N`. -/
@[book "def:modh-homomorphism"]
abbrev ModuleHom (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    Type _ :=
  M →ₗ[R] N

variable (R) in
/-- A module isomorphism is a bijective homomorphism, `M ≃ₗ[R] N`. -/
@[book "def:modh-homomorphism"]
abbrev ModuleIso (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    Type _ :=
  M ≃ₗ[R] N

variable (R) in
/-- A submodule is a subgroup that is closed under the product by scalars. -/
@[book "def:modh-submodule"]
abbrev RSubmodule (M : Type*) [AddCommGroup M] [Module R M] : Type _ :=
  Submodule R M

/-- A subset `N` is a submodule exactly when it is not empty and `rn + n' ∈ N` for all `r`, `n`
and `n'`. -/
@[book "prop:modh-submodule-test"]
theorem submodule_test (S : Set M) :
    (∃ T : Submodule R M, (T : Set M) = S) ↔
      S.Nonempty ∧ ∀ (r : R), ∀ n ∈ S, ∀ n' ∈ S, r • n + n' ∈ S := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨⟨0, T.zero_mem⟩, fun r n hn n' hn' => T.add_mem (T.smul_mem r hn) hn'⟩
  · rintro ⟨⟨x, hx⟩, h⟩
    have h0 : (0 : M) ∈ S := by simpa using h (-1) x hx x hx
    refine ⟨{ carrier := S
              add_mem' := fun {a b} ha hb => by simpa using h 1 a ha b hb
              zero_mem' := h0
              smul_mem' := fun r a ha => by simpa using h r a ha 0 h0 }, rfl⟩

/-- The kernel and the image of a homomorphism are submodules, and the map is injective exactly
when its kernel is zero. -/
@[book "prop:modh-kernel-image"]
theorem kernel_image (φ : M →ₗ[R] N) :
    (∀ m, m ∈ LinearMap.ker φ ↔ φ m = 0) ∧ (∀ n, n ∈ LinearMap.range φ ↔ ∃ m, φ m = n) ∧
      (Injective φ ↔ LinearMap.ker φ = ⊥) :=
  ⟨fun _ => LinearMap.mem_ker, fun _ => LinearMap.mem_range, LinearMap.ker_eq_bot.symm⟩

variable (R) in
/-- A module is cyclic when it is `Rm` for one element `m`. -/
@[book "def:modh-cyclic"]
def IsCyclicModule (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  ∃ m : M, (⊤ : Submodule R M) = Submodule.span R {m}

/-- The quotient module `M / N`, with `r(m + N) = rm + N`. -/
@[book "def:modh-quotient"]
abbrev QuotientModule (T : Submodule R M) : Type _ :=
  M ⧸ T

/-- The product by scalars on the quotient is `r(m + N) = rm + N`, and the quotient map is
`m ↦ m + N`. -/
theorem quotient_smul (T : Submodule R M) (r : R) (m : M) :
    (Submodule.Quotient.mk (r • m) : M ⧸ T) = r • Submodule.Quotient.mk m ∧
      T.mkQ m = Submodule.Quotient.mk m := by
  rw [Submodule.Quotient.mk_smul]
  exact ⟨rfl, rfl⟩

/-- The isomorphism theorems: `M / ker φ ≅ im φ` by `m + ker φ ↦ φ(m)`, `(A + B)/B ≅ A/(A ∩ B)`,
`(M/N)/(L/N) ≅ M/L`, and `L ↦ π(L)` is a bijection, which keeps inclusions, from the
submodules of `M` that contain `N` to the submodules of `M/N`, with inverse `L' ↦ π⁻¹(L')`. In
Lean `N` is `T`, and the bijection is an order isomorphism written from `M/N` to `M`. -/
@[book "thm:modh-isomorphism-theorems"]
theorem isomorphism_theorems (φ : M →ₗ[R] N) (A B T L : Submodule R M) (hTL : T ≤ L) :
    (∀ m, (φ.quotKerEquivRange (Submodule.Quotient.mk m) : N) = φ m) ∧
      Nonempty ((↥(A ⊔ B) ⧸ B.comap (A ⊔ B).subtype) ≃ₗ[R] ↥A ⧸ B.comap A.subtype) ∧
      Nonempty (((M ⧸ T) ⧸ L.map T.mkQ) ≃ₗ[R] M ⧸ L) ∧
      ∃ e : Submodule R (M ⧸ T) ≃o Set.Ici T,
        (∀ L' : Submodule R (M ⧸ T), (e L' : Submodule R M) = L'.comap T.mkQ) ∧
          ∀ L' : Set.Ici T, e.symm L' = (L' : Submodule R M).map T.mkQ := by
  refine ⟨fun m => by rw [LinearMap.quotKerEquivRange_apply_mk], ?_,
    ⟨Submodule.quotientQuotientEquivQuotient T L hTL⟩,
    ⟨Submodule.comapMkQRelIso T, fun _ => rfl, fun _ => rfl⟩⟩
  have e := (LinearMap.quotientInfEquivSupQuotient A B).symm
  rw [Submodule.comap_subtype_self, top_inf_eq] at e
  exact ⟨e⟩

/-- `Hom_R(M, N)` is an `R`-module with the operations point by point. -/
@[book "prop:modh-hom-module"]
theorem hom_module :
    Nonempty (Module R (M →ₗ[R] N)) ∧ (∀ (φ ψ : M →ₗ[R] N) m, (φ + ψ) m = φ m + ψ m) ∧
      ∀ (r : R) (φ : M →ₗ[R] N) m, (r • φ) m = r • φ m :=
  ⟨⟨inferInstance⟩, fun φ ψ m => LinearMap.add_apply φ ψ m,
    fun r φ m => LinearMap.smul_apply r φ m⟩

/-- The map `Hom_R(R, M) → M`, `φ ↦ φ(1)`, is an isomorphism. -/
@[book "prop:modh-hom-from-r"]
theorem hom_from_r : ∃ e : (R →ₗ[R] M) ≃ₗ[R] M, ∀ φ, e φ = φ 1 :=
  ⟨LinearMap.ringLmapEquivSelf R R M, fun _ => rfl⟩

variable (R) in
/-- The direct sum `M_1 ⊕ ⋯ ⊕ M_k` is the module of tuples, with the operations entry by
entry. -/
@[book "def:modh-direct-sum"]
abbrev DirectSumModules {k : ℕ} (M : Fin k → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] : Type _ :=
  ∀ i, M i

/-- The operations on a direct sum are entry by entry. -/
theorem directSum_apply {k : ℕ} (M : Fin k → Type*) [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] (x y : DirectSumModules R M) (r : R) (i : Fin k) :
    (x + y) i = x i + y i ∧ (r • x) i = r • x i :=
  ⟨rfl, rfl⟩

/-- If `N + K = M` and `N ∩ K = 0`, then `(n, k) ↦ n + k` is an isomorphism `N ⊕ K → M`, and
each `m` is `n + k` for exactly one pair. -/
@[book "prop:modh-internal"]
theorem internal (S K : Submodule R M) (h1 : S ⊔ K = ⊤) (h2 : S ⊓ K = ⊥) :
    (∃ e : (S × K) ≃ₗ[R] M, ∀ n k, e (n, k) = (n : M) + k) ∧
      ∀ m : M, ∃ n : S, ∃ k : K, (n : M) + k = m ∧
        ∀ (n' : S) (k' : K), (n' : M) + k' = m → n' = n ∧ k' = k := by
  have hc : IsCompl S K := ⟨disjoint_iff.mpr h2, codisjoint_iff.mpr h1⟩
  exact ⟨⟨Submodule.prodEquivOfIsCompl S K hc,
    fun n k => Submodule.coe_prodEquivOfIsCompl' S K hc (n, k)⟩,
    Submodule.existsUnique_add_of_isCompl hc⟩

/-- A submodule `N` is a direct summand exactly when there is `p : M → N` with `p(n) = n` for all
`n ∈ N`, and then `M = N ⊕ ker p`. -/
@[book "prop:modh-summand"]
theorem summand (S : Submodule R M) :
    ((∃ K : Submodule R M, IsCompl S K) ↔ ∃ p : M →ₗ[R] S, ∀ n : S, p n = n) ∧
      ∀ p : M →ₗ[R] S, (∀ n : S, p n = n) → IsCompl S (LinearMap.ker p) := by
  refine ⟨⟨fun ⟨K, h⟩ => ⟨Submodule.projectionOnto S K h,
    fun n => Submodule.projectionOnto_apply_left h n⟩,
    fun ⟨p, hp⟩ => ⟨LinearMap.ker p, LinearMap.isCompl_of_proj hp⟩⟩,
    fun p hp => LinearMap.isCompl_of_proj hp⟩

variable (R) in
/-- A module is free when it has a basis. -/
@[book "def:modh-free"]
def IsFreeModule (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  ∃ S : Set M, Nonempty (Module.Basis S R M)

/-- A free module of the book is `Module.Free R M` of Mathlib. -/
theorem isFreeModule_iff : IsFreeModule R M ↔ Module.Free R M :=
  (Module.free_iff_set R M).symm

/-- A homomorphism from a free module is fixed by its values on a basis, and these values can be
any family. -/
@[book "thm:modh-free-universal"]
theorem free_universal {ι : Type*} (b : Module.Basis ι R M) (n : ι → N) :
    ∃! φ : M →ₗ[R] N, ∀ i, φ (b i) = n i :=
  ⟨b.constr R n, fun i => b.constr_basis R n i,
    fun ψ hψ => b.ext fun i => by rw [hψ, b.constr_basis]⟩

/-- If `(m_i)` spans `M` and `F` is free with basis `(e_i)`, then `e_i ↦ m_i` is onto and
`M ≅ F / ker π`. -/
@[book "prop:modh-quotient-of-free"]
theorem quotient_of_free {ι F : Type*} [AddCommGroup F] [Module R F] (b : Module.Basis ι R F)
    (m : ι → M) (hm : Submodule.span R (Set.range m) = ⊤) :
    Surjective (b.constr R m) ∧ Nonempty ((F ⧸ LinearMap.ker (b.constr R m)) ≃ₗ[R] M) := by
  have hs : Surjective (b.constr R m) := by
    rw [← LinearMap.range_eq_top, Module.Basis.constr_range, hm]
  exact ⟨hs, ⟨(b.constr R m).quotKerEquivOfSurjective hs⟩⟩

/-- A module spanned by `n` elements is `R^n / K` for a submodule `K`. -/
@[book "prop:modh-quotient-of-free"]
theorem quotient_of_fin (n : ℕ) (m : Fin n → M) (hm : Submodule.span R (Set.range m) = ⊤) :
    ∃ K : Submodule R (Fin n → R), Nonempty (((Fin n → R) ⧸ K) ≃ₗ[R] M) :=
  ⟨_, (quotient_of_free (Pi.basisFun R (Fin n)) m hm).2⟩

/-- The `n × m` matrices are `Hom_R(R^m, R^n)`, the product of matrices is the composite, and
`v ↦ Av` is an isomorphism exactly when `det A` is a unit. -/
@[book "prop:modh-free-matrices"]
theorem free_matrices (n m : ℕ) :
    (∃ e : Matrix (Fin n) (Fin m) R ≃ₗ[R] ((Fin m → R) →ₗ[R] (Fin n → R)),
        ∀ A v, e A v = A *ᵥ v) ∧
      (∀ (l : ℕ) (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin m) (Fin l) R) v,
        A *ᵥ (B *ᵥ v) = (A * B) *ᵥ v) ∧
      ∀ A : Matrix (Fin n) (Fin n) R, Bijective A.mulVec ↔ IsUnit A.det := by
  refine ⟨⟨Matrix.toLin', fun A v => Matrix.toLin'_apply A v⟩,
    fun _ A B v => Matrix.mulVec_mulVec v A B, fun A => ?_⟩
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_surjective_iff_isUnit]
  refine ⟨fun h => h.2, fun h => ⟨fun v w hvw => ?_, h⟩⟩
  have hA : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (Matrix.mulVec_surjective_iff_isUnit.mp h)
  have := congrArg (A⁻¹ *ᵥ ·) hvw
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA] using this

end Basic

section Rank

variable {R : Type*} [CommRing R] [Nontrivial R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Over a nonzero commutative ring, `R^m ≅ R^n` gives `m = n`, and two finite bases of a module
have the same number of elements. -/
@[book "thm:modh-rank"]
theorem rank_unique (m n : ℕ) :
    ((Fin m → R) ≃ₗ[R] (Fin n → R)) → m = n := by
  intro e
  have := e.finrank_eq
  rwa [Module.finrank_fin_fun, Module.finrank_fin_fun] at this

/-- Two finite bases of a free module have the same number of elements. -/
@[book "thm:modh-rank"]
theorem basis_card_eq {m n : ℕ} (b : Module.Basis (Fin m) R M) (b' : Module.Basis (Fin n) R M) :
    m = n := by
  have h1 := Module.finrank_eq_card_basis b
  have h2 := Module.finrank_eq_card_basis b'
  simp only [Fintype.card_fin] at h1 h2
  omega

variable (R M) in
/-- The rank of a free module with a finite basis is the number of elements of a basis. -/
@[book "def:modh-rank"]
noncomputable def freeRank : ℕ :=
  Module.finrank R M

/-- A basis with `n` elements gives rank `n`. -/
theorem freeRank_eq {n : ℕ} (b : Module.Basis (Fin n) R M) : freeRank R M = n := by
  rw [freeRank, Module.finrank_eq_card_basis b, Fintype.card_fin]

end Rank

/-- The `ℤ`-module `ℚ` is not free. -/
@[book "prop:modh-q-not-free"]
theorem q_not_free : ¬ Module.Free ℤ ℚ := by
  intro h
  obtain ⟨S, ⟨b⟩⟩ := (Module.free_iff_set ℤ ℚ).mp h
  obtain ⟨i⟩ := b.index_nonempty
  have h2 : b i = (2 : ℤ) • (b i / 2) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  have := congrArg (fun x => b.repr x i) h2
  simp only [Module.Basis.repr_self, Finsupp.single_eq_same, map_smul, Finsupp.smul_apply,
    smul_eq_mul] at this
  omega

section Split

variable {R : Type*} [CommRing R] {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- A short exact sequence `0 → N → M → P → 0` splits when `g` has a right inverse. -/
@[book "def:modh-split"]
def Splits (_f : N →ₗ[R] M) (g : M →ₗ[R] P) : Prop :=
  ∃ s : P →ₗ[R] M, g ∘ₗ s = LinearMap.id

/-- The splitting lemma: `g` has a right inverse, exactly when `f` has a left inverse, exactly
when there is an isomorphism `h : N ⊕ P → M` with `h(n, 0) = f(n)` and `g(h(n, p)) = p`. -/
@[book "thm:modh-split"]
theorem split_tfae (f : N →ₗ[R] M) (g : M →ₗ[R] P) (h : Function.Exact f g)
    (hf : Injective f) (hg : Surjective g) :
    List.TFAE [∃ s : P →ₗ[R] M, g ∘ₗ s = LinearMap.id,
      ∃ r : M →ₗ[R] N, r ∘ₗ f = LinearMap.id,
      ∃ e : (N × P) ≃ₗ[R] M, ∀ n p, e (n, 0) = f n ∧ g (e (n, p)) = p] := by
  have h3 : (∃ e : (N × P) ≃ₗ[R] M, ∀ n p, e (n, 0) = f n ∧ g (e (n, p)) = p) ↔
      ∃ e : M ≃ₗ[R] N × P, f = e.symm ∘ₗ LinearMap.inl R N P ∧
        g = LinearMap.snd R N P ∘ₗ e := by
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e.symm, ?_, ?_⟩
      · ext n
        simp [(he n 0).1]
      · ext m
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.snd_apply,
          LinearEquiv.coe_coe]
        conv_lhs => rw [← e.apply_symm_apply m]
        exact (he _ _).2
    · rintro ⟨e, h1, h2⟩
      refine ⟨e.symm, fun n p => ⟨?_, ?_⟩⟩
      · rw [h1]
        simp
      · rw [h2]
        simp
  rw [h3]
  exact h.split_tfae hf hg

/-- If `P` is free, every short exact sequence `0 → N → M → P → 0` splits and
`M ≅ N ⊕ P`. -/
@[book "prop:modh-free-splits"]
theorem free_splits [Module.Free R P] (f : N →ₗ[R] M) (g : M →ₗ[R] P) (h : Function.Exact f g)
    (hf : Injective f) (hg : Surjective g) :
    Splits f g ∧ Nonempty (M ≃ₗ[R] N × P) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  have key := (h.split_tfae hf hg).out 1 3
  obtain ⟨e, -⟩ := key.mp ⟨s, hs⟩
  exact ⟨⟨s, hs⟩, ⟨e⟩⟩

end Split

section Cyclic

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- `Rm ≅ R / Ann(m)`, and a cyclic module is `R / I` with `I` its annihilator. -/
@[book "prop:modh-cyclic"]
theorem cyclic (m : M) :
    (∃ I : Ideal R, (∀ r, r ∈ I ↔ r • m = 0) ∧
      Nonempty (Submodule.span R {m} ≃ₗ[R] R ⧸ I)) ∧
      (IsCyclicModule R M → ∃ I : Ideal R, Nonempty (M ≃ₗ[R] R ⧸ I) ∧
        ∀ r, r ∈ I ↔ ∀ x : M, r • x = 0) := by
  refine ⟨⟨Ideal.torsionOf R M m, fun r => Ideal.mem_torsionOf_iff m r,
    ⟨(Ideal.quotTorsionOfEquivSpanSingleton R M m).symm⟩⟩, ?_⟩
  rintro ⟨g, hg⟩
  refine ⟨Ideal.torsionOf R M g, ⟨((Ideal.quotTorsionOfEquivSpanSingleton R M g).trans
    ((LinearEquiv.ofEq _ _ hg.symm).trans Submodule.topEquiv)).symm⟩, fun r => ?_⟩
  rw [Ideal.mem_torsionOf_iff]
  refine ⟨fun hr x => ?_, fun hr => hr g⟩
  have hx : x ∈ Submodule.span R {g} := hg ▸ Submodule.mem_top
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hx
  rw [smul_comm, hr, smul_zero]

end Cyclic

section Torsion

variable {R : Type*} [CommRing R] [IsDomain R] {M : Type*} [AddCommGroup M] [Module R M]

/-- An element `m` is a torsion element when `rm = 0` for some `r ≠ 0`. -/
@[book "def:modh-torsion"]
def IsTorsionElem (m : M) : Prop :=
  ∃ r : R, r ≠ 0 ∧ r • m = 0

variable (R M) in
/-- The set `M_tors` of the torsion elements. -/
@[book "def:modh-torsion"]
def torsionSet : Set M :=
  {m | IsTorsionElem (R := R) m}

variable (R M) in
/-- A torsion module has `M_tors = M`. -/
@[book "def:modh-torsion"]
def IsTorsionModule : Prop :=
  ∀ m : M, IsTorsionElem (R := R) m

variable (R M) in
/-- A torsion-free module has `M_tors = 0`. -/
@[book "def:modh-torsion"]
def IsTorsionFree : Prop :=
  ∀ m : M, IsTorsionElem (R := R) m → m = 0

/-- The torsion elements are the elements of `Submodule.torsion R M` of Mathlib. -/
theorem mem_torsion_iff_isTorsionElem (m : M) :
    m ∈ Submodule.torsion R M ↔ IsTorsionElem (R := R) m := by
  rw [Submodule.mem_torsion_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩
    exact ⟨a, nonZeroDivisors.ne_zero ha, h⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩, h⟩

/-- Over a domain, `M_tors` is a submodule and `M / M_tors` is torsion-free. -/
@[book "prop:modh-torsion-submodule"]
theorem torsion_submodule :
    (∃ T : Submodule R M, (T : Set M) = torsionSet R M) ∧
      IsTorsionFree R (M ⧸ Submodule.torsion R M) := by
  refine ⟨⟨Submodule.torsion R M, Set.ext fun m => mem_torsion_iff_isTorsionElem m⟩,
    fun x hx => ?_⟩
  have := (mem_torsion_iff_isTorsionElem x).mpr hx
  rwa [Submodule.QuotientTorsion.torsion_eq_bot, Submodule.mem_bot] at this

end Torsion

section Presentation

variable {R : Type*} [CommRing R]

/-- The submodule `AR^k` of `R^n` spanned by the columns of `A`. -/
@[book "def:modh-presentation"]
def colSpan {n k : ℕ} (A : Matrix (Fin n) (Fin k) R) : Submodule R (Fin n → R) :=
  LinearMap.range A.mulVecLin

/-- `AR^k` is the span of the columns of `A`. -/
theorem colSpan_eq {n k : ℕ} (A : Matrix (Fin n) (Fin k) R) :
    colSpan A = Submodule.span R (Set.range A.col) :=
  Matrix.range_mulVecLin A

/-- The module `R^n / AR^k` presented by `A`. -/
@[book "def:modh-presentation"]
abbrev PresentedModule {n k : ℕ} (A : Matrix (Fin n) (Fin k) R) : Type _ :=
  (Fin n → R) ⧸ colSpan A

/-- `A` is a presentation matrix of `M` when `M ≅ R^n / AR^k`. -/
@[book "def:modh-presentation"]
def IsPresentationMatrix {n k : ℕ} (A : Matrix (Fin n) (Fin k) R) (M : Type*) [AddCommGroup M]
    [Module R M] : Prop :=
  Nonempty (M ≃ₗ[R] PresentedModule A)

/-- For invertible `P` and `Q`, `R^n / AR^k ≅ R^n / (PAQ)R^k`. -/
@[book "prop:modh-change-presentation"]
theorem change_presentation {n k : ℕ} (A : Matrix (Fin n) (Fin k) R)
    (P : Matrix (Fin n) (Fin n) R) (Q : Matrix (Fin k) (Fin k) R) (hP : IsUnit P)
    (hQ : IsUnit Q) : Nonempty (PresentedModule A ≃ₗ[R] PresentedModule (P * A * Q)) := by
  have hPd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  let e : (Fin n → R) ≃ₗ[R] (Fin n → R) := LinearEquiv.ofLinearMap P.mulVecLin P⁻¹.mulVecLin
    (by rw [← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv P hPd, Matrix.mulVecLin_one])
    (by rw [← Matrix.mulVecLin_mul, Matrix.nonsing_inv_mul P hPd, Matrix.mulVecLin_one])
  have hQ' : LinearMap.range Q.mulVecLin = ⊤ :=
    LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr hQ)
  refine ⟨Submodule.Quotient.equiv _ _ e ?_⟩
  change Submodule.map P.mulVecLin (LinearMap.range A.mulVecLin) =
    LinearMap.range (P * A * Q).mulVecLin
  rw [Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ hQ', Matrix.mulVecLin_mul,
    LinearMap.range_comp]

end Presentation

end Math3.A4
