/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.RepresentationTheory.Induced
import Mathlib.Tactic.TFAE
import Math3.Core

/-!
# A6 Chapter 6: Hom and the tensor-hom adjunction

This module states and proves results of Chapter 6 of the volume A6.

* `Hom(R/I, N)`, Hom out of sums and into products, and the left exactness of Hom.
* Projective modules by the functor `Hom(P, -)`.
* Dual modules, the double dual, and `M* ⊗ N ≅ Hom(M, N)` for finite projective `M`.
* The tensor-hom adjunction, extension of scalars, induced modules and Frobenius reciprocity.
* Tensoring is right exact and keeps direct sums.

Not stated here: part 2 of `prop:hadj-cyclic-hom`, sums and products of families with more
than two members in `prop:hadj-sums-products`, part 3 of `prop:hadj-double-dual`, the
bimodule form and the naturality of `thm:hadj-adjunction`, parts 1 and 2 of
`prop:hadj-left-adjoint`, and the rows of the chapter that the sort marks as not now.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A6

open Function TensorProduct

universe u

section HomBasics

variable {R : Type*} [Ring R] {N : Type*} [AddCommGroup N] [Module R N]

/-- **Proposition.** Let `I` be a left ideal of `R` and `N` a left `R`-module. The map
`Hom_R(R/I, N) → N[I]`, `f ↦ f(1 + I)`, is an isomorphism of groups.

In Lean: part 1: the value `f(1 + I)` is killed by `I`, the map is one to one, and each element that
`I` kills is a value.

Partial: Part 2, the gcd formula, is left out. -/
@[book "prop:hadj-cyclic-hom"]
theorem cyclic_hom_book (I : Submodule R R) :
    (∀ f : (R ⧸ I) →ₗ[R] N, ∀ a ∈ I, a • f (I.mkQ 1) = 0) ∧
    Injective (fun f : (R ⧸ I) →ₗ[R] N => f (I.mkQ 1)) ∧
    ∀ n : N, (∀ a ∈ I, a • n = 0) → ∃ f : (R ⧸ I) →ₗ[R] N, f (I.mkQ 1) = n := by
  refine ⟨fun f a ha => ?_, fun f g h => Submodule.linearMap_qext I (LinearMap.ext_ring h),
    fun n hn => ?_⟩
  · have h0 : a • I.mkQ (1 : R) = 0 := by
      rw [← map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ha
    rw [← map_smul, h0, map_zero]
  · have hle : I ≤ LinearMap.ker (LinearMap.toSpanSingleton R N n) := fun a ha =>
      LinearMap.mem_ker.mpr (by rw [LinearMap.toSpanSingleton_apply]; exact hn a ha)
    refine ⟨I.liftQ (LinearMap.toSpanSingleton R N n) hle, ?_⟩
    rw [Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply, one_smul]

end HomBasics

section Exactness

variable {R : Type*} [Ring R]

/-- **Theorem (left exactness of Hom).** If `0 → A → B → C` is exact, then
`0 → Hom(M, A) → Hom(M, B) → Hom(M, C)` is exact. If `A → B → C → 0` is exact, then
`0 → Hom(C, N) → Hom(B, N) → Hom(A, N)` is exact.

In Lean: the maps `f_*` and `g_*` are composition on the left, and `g^*` and `f^*` are
composition on the right. -/
@[book "thm:hadj-left-exact"]
theorem left_exact_book {A B C : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] (M N : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f : A →ₗ[R] B} {g : B →ₗ[R] C} (hfg : Exact f g) :
    (Injective f → Injective (fun u : M →ₗ[R] A => f ∘ₗ u) ∧
      Exact (fun u : M →ₗ[R] A => f ∘ₗ u) (fun v : M →ₗ[R] B => g ∘ₗ v)) ∧
    (Surjective g → Injective (fun w : C →ₗ[R] N => w ∘ₗ g) ∧
      Exact (fun w : C →ₗ[R] N => w ∘ₗ g) (fun v : B →ₗ[R] N => v ∘ₗ f)) := by
  refine ⟨fun hf => ⟨fun u u' h => LinearMap.ext fun x => hf (LinearMap.congr_fun h x),
    fun v => ⟨fun hv => ?_, ?_⟩⟩, fun hg => ⟨fun w w' h => (LinearMap.cancel_right hg).mp h,
    fun v => ⟨fun hv => ?_, ?_⟩⟩⟩
  · have hmem : ∀ x, v x ∈ LinearMap.range f := fun x =>
      LinearMap.mem_range.mpr ((hfg (v x)).mp (LinearMap.congr_fun hv x))
    have key : ∀ y : LinearMap.range f, f ((LinearEquiv.ofInjective f hf).symm y) = y :=
      fun y => by rw [← LinearEquiv.ofInjective_apply (h := hf), LinearEquiv.apply_symm_apply]
    exact ⟨(LinearEquiv.ofInjective f hf).symm.toLinearMap ∘ₗ
      v.codRestrict (LinearMap.range f) hmem, LinearMap.ext fun x => key _⟩
  · rintro ⟨u, rfl⟩
    change g ∘ₗ (f ∘ₗ u) = 0
    rw [← LinearMap.comp_assoc, hfg.linearMap_comp_eq_zero, LinearMap.zero_comp]
  · have hle : LinearMap.ker g ≤ LinearMap.ker v := fun b hb => by
      obtain ⟨a, rfl⟩ := (hfg b).mp (LinearMap.mem_ker.mp hb)
      exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hv a)
    refine ⟨(LinearMap.ker g).liftQ v hle ∘ₗ (g.quotKerEquivOfSurjective hg).symm.toLinearMap,
      LinearMap.ext fun b => ?_⟩
    change (LinearMap.ker g).liftQ v hle ((g.quotKerEquivOfSurjective hg).symm (g b)) = v b
    rw [(LinearEquiv.symm_apply_eq _).mpr (LinearMap.quotKerEquivOfSurjective_apply_mk g hg b).symm,
      Submodule.liftQ_apply]
  · rintro ⟨w, rfl⟩
    change (w ∘ₗ g) ∘ₗ f = 0
    rw [LinearMap.comp_assoc, hfg.linearMap_comp_eq_zero, LinearMap.comp_zero]

/-- **Theorem.** For a left `R`-module `P` the following are equivalent. 1. `P` is projective.
2. For each onto map `p : B → C`, the map `p_* : Hom(P, B) → Hom(P, C)` is onto. 3. For each
short exact sequence `0 → A → B → C → 0`, the sequence
`0 → Hom(P, A) → Hom(P, B) → Hom(P, C) → 0` is exact.

In Lean: the modules are in the universe of `R`. -/
@[book "thm:hadj-projective"]
theorem projective_book {R : Type u} [Ring R] (P : Type u) [AddCommGroup P] [Module R P] :
    List.TFAE [Module.Projective R P,
      ∀ (B C : Type u) [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
        (p : B →ₗ[R] C), Surjective p → Surjective (fun u : P →ₗ[R] B => p ∘ₗ u),
      ∀ (A B C : Type u) [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
        [AddCommGroup C] [Module R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C), Injective f →
        Exact f g → Surjective g → Injective (fun u : P →ₗ[R] A => f ∘ₗ u) ∧
          Exact (fun u : P →ₗ[R] A => f ∘ₗ u) (fun v : P →ₗ[R] B => g ∘ₗ v) ∧
          Surjective (fun v : P →ₗ[R] B => g ∘ₗ v)] := by
  tfae_have 1 → 2 := by
    intro h B C _ _ _ _ p hp w
    exact Module.projective_lifting_property p w hp
  tfae_have 2 → 1 := fun h => Module.Projective.of_lifting_property (fun f g hf => h _ _ f hf g)
  tfae_have 2 → 3 := by
    intro h A B C _ _ _ _ _ _ f g hf hfg hg
    exact ⟨((left_exact_book P P hfg).1 hf).1, ((left_exact_book P P hfg).1 hf).2,
      h B C g hg⟩
  tfae_have 3 → 2 := by
    intro h B C _ _ _ _ p hp
    exact (h (LinearMap.ker p) B C (LinearMap.ker p).subtype p (Submodule.injective_subtype _)
      (LinearMap.exact_subtype_ker_map p) hp).2.2
  tfae_finish

end Exactness

section Duals

variable {R : Type*} [CommRing R] {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- **Proposition.** `Hom(M_1 ⊕ M_2, N) ≅ Hom(M_1, N) × Hom(M_2, N)` and
`Hom(M, N_1 × N_2) ≅ Hom(M, N_1) × Hom(M, N_2)`.

In Lean: two summands, by `LinearMap.coprodEquiv` and `LinearMap.prodEquiv`.

Partial: Sums and products of any family and the matrices of part 3 are left out. -/
@[book "prop:hadj-sums-products"]
theorem sums_products_book {M₁ M₂ N₁ N₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂]
    [Module R N₂] :
    Nonempty (((M₁ →ₗ[R] N) × (M₂ →ₗ[R] N)) ≃ₗ[R] (M₁ × M₂ →ₗ[R] N)) ∧
    Nonempty (((M →ₗ[R] N₁) × (M →ₗ[R] N₂)) ≃ₗ[R] (M →ₗ[R] N₁ × N₂)) :=
  ⟨⟨LinearMap.coprodEquiv (S := R)⟩, ⟨LinearMap.prodEquiv (S := R)⟩⟩

variable (R M) in
/-- **Definition (dual module).** The dual module of `M` is `M* = Hom_R(M, R)`. For
`f : M → N` the dual map is `f* : N* → M*`, `φ ↦ φ f`.

In Lean: `Module.Dual R M`, and the dual map is `LinearMap.dualMap`. -/
@[book "def:hadj-dual-module"]
abbrev DualBook : Type _ := Module.Dual R M

/-- **Proposition.** 1. `ev_M` is linear, and `f** ev_M = ev_N f`. 2. If `M` is finitely
generated and projective, `ev_M` is an isomorphism.

In Lean: parts 1 and 2, with `Module.Dual.eval`.

Partial: Part 3, on finitely generated abelian groups, is left out. -/
@[book "prop:hadj-double-dual"]
theorem double_dual_book (f : M →ₗ[R] N) :
    f.dualMap.dualMap ∘ₗ Module.Dual.eval R M = Module.Dual.eval R N ∘ₗ f ∧
    ∀ [Module.Finite R M] [Module.Projective R M], Bijective (Module.Dual.eval R M) := by
  refine ⟨LinearMap.ext fun x => LinearMap.ext fun φ => rfl, ?_⟩
  intro _ _
  apply Module.bijective_dual_eval

/-- **Theorem.** There is exactly one linear map `θ : M* ⊗ N → Hom(M, N)` with
`θ(φ ⊗ n)(m) = φ(m) n`. If `M` is finitely generated and projective, `θ` is an isomorphism.

In Lean: `θ` is `dualTensorHom R M N`. -/
@[book "thm:hadj-dual-tensor"]
theorem dual_tensor_book :
    (∃! θ : Module.Dual R M ⊗[R] N →ₗ[R] M →ₗ[R] N, ∀ φ n m, θ (φ ⊗ₜ n) m = φ m • n) ∧
    ∀ [Module.Finite R M] [Module.Projective R M], Bijective (dualTensorHom R M N) := by
  refine ⟨⟨dualTensorHom R M N, fun φ n m => dualTensorHom_apply φ m n,
    fun θ hθ => ext' fun φ n => LinearMap.ext fun m => by rw [hθ, dualTensorHom_apply]⟩, ?_⟩
  intro _ _
  apply dualTensorHom_bijective

/-- **Theorem (tensor-hom adjunction).** The map
`Φ : Hom(M ⊗ N, P) → Hom(N, Hom(M, P))`, `Φ(f)(n)(m) = f(m ⊗ n)`, is an isomorphism.

In Lean: over a commutative ring `R`, by `TensorProduct.lift.equiv` and the swap
`TensorProduct.comm`.

Partial: The form for bimodules over two rings and the naturality of part 3 are left out. -/
@[book "thm:hadj-adjunction"]
theorem adjunction_book :
    ∃ Φ : (M ⊗[R] N →ₗ[R] P) ≃ₗ[R] (N →ₗ[R] M →ₗ[R] P), ∀ f n m, Φ f n m = f (m ⊗ₜ n) :=
  ⟨((TensorProduct.comm R M N).arrowCongr (LinearEquiv.refl R P)).trans
    (TensorProduct.lift.equiv (RingHom.id R) N M P).symm, fun f n m => by simp⟩

/-- **Theorem (extension of scalars).** The map `Hom_S(S ⊗_R M, N) → Hom_R(M, N)`,
`f ↦ f ι`, is an isomorphism, with inverse `g ↦ (s ⊗ m ↦ s g(m))`. So each `R`-linear map
`M → N` extends to exactly one `S`-linear map `S ⊗_R M → N`.

In Lean: for commutative rings, by `LinearMap.liftBaseChange`.

Partial: Rings that are not commutative are left out. -/
@[book "thm:hadj-scalars"]
theorem scalars_book {S : Type*} [CommRing S] [Algebra R S] [Module S N] [IsScalarTower R S N]
    (g : M →ₗ[R] N) : ∃! h : S ⊗[R] M →ₗ[S] N, ∀ m, h (1 ⊗ₜ m) = g m := by
  refine ⟨g.liftBaseChange S, fun m => by simp, fun h hh => ?_⟩
  refine TensorProduct.AlgebraTensorModule.ext fun s m => ?_
  have hs : s ⊗ₜ[R] m = s • ((1 : S) ⊗ₜ[R] m) := by rw [smul_tmul', smul_eq_mul, mul_one]
  rw [hs, map_smul, map_smul, hh, LinearMap.liftBaseChange_tmul, one_smul]

/-- **Proposition.** Tensoring with `M` keeps exact sequences `N' → N → N'' → 0`, and the
map `⨁ (M ⊗ N_i) → M ⊗ ⨁ N_i` is an isomorphism.

In Lean: parts 3 and 4 over a commutative ring, by `lTensor_exact` and
`TensorProduct.directSumRight`.

Partial: Rings that are not commutative and parts 1 and 2, the tests by Hom, are left out. -/
@[book "prop:hadj-left-adjoint"]
theorem left_adjoint_book {N' N'' : Type*} [AddCommGroup N'] [Module R N'] [AddCommGroup N'']
    [Module R N''] {f : N' →ₗ[R] N} {g : N →ₗ[R] N''} (hfg : Exact f g) (hg : Surjective g)
    {ι : Type*} [DecidableEq ι] (Q : ι → Type*) [∀ i, AddCommGroup (Q i)] [∀ i, Module R (Q i)] :
    (Exact (f.lTensor M) (g.lTensor M) ∧ Surjective (g.lTensor M)) ∧
    ∃ e : M ⊗[R] DirectSum ι Q ≃ₗ[R] DirectSum ι (fun i => M ⊗[R] Q i),
      ∀ (x : M) i (y : Q i), e (x ⊗ₜ DirectSum.lof R ι Q i y) =
        DirectSum.lof R ι (fun i => M ⊗[R] Q i) i (x ⊗ₜ y) :=
  ⟨⟨lTensor_exact M hfg hg, LinearMap.lTensor_surjective M hg⟩, directSumRight R R M Q,
    fun x i y => by rw [directSumRight_tmul_lof]⟩

end Duals

section Induced

variable {k G : Type u} [CommRing k] [Group G]

/-- **Definition (induced module).** For a subgroup `H` of `G` and a `k[H]`-module `V`, the
induced module is `Ind_H^G V = k[G] ⊗_{k[H]} V` with `g(x ⊗ v) = g x ⊗ v`.

In Lean: the Mathlib representation `Rep.ind` along the inclusion `H → G`. -/
@[book "def:hadj-induced-module"]
noncomputable abbrev InducedBook (H : Subgroup G) (V : Rep.{u} k H) : Rep.{u} k G :=
  Rep.ind H.subtype V

/-- **Proposition (Frobenius reciprocity).**
`Hom_{k[G]}(Ind_H^G V, W) ≅ Hom_{k[H]}(V, Res W)`, `f ↦ (v ↦ f(1 ⊗ v))`.

In Lean: the equivalence `Rep.indResHomEquiv`.

Partial: The isomorphism is shown to exist. The formula `f ↦ (v ↦ f(1 ⊗ v))` for it is left
out. -/
@[book "prop:hadj-frobenius-reciprocity"]
theorem frobenius_reciprocity_book (H : Subgroup G) (V : Rep.{u} k H) (W : Rep.{u} k G) :
    Nonempty ((InducedBook H V ⟶ W) ≃ₗ[k] (V ⟶ Rep.res H.subtype W)) :=
  ⟨Rep.indResHomEquiv H.subtype V W⟩

end Induced

end Math3.A6
