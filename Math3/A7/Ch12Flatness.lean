/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Colimit.Module
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Math3.A7.Ch01PrimeSpectrum
import Math3.A7.Ch07PrincipalIdealTheorem
import Math3.A7.Ch08Completion
import Math3.A7.Ch09HilbertSamuel

/-!
# A7 Chapter 12: Flatness

The statements of Chapter 12 of A7 Commutative Algebra. A flat module is Mathlib's `Module.Flat`, a
faithfully flat module is `Module.FaithfullyFlat`, and a faithfully flat ring map is
`RingHom.FaithfullyFlat`. The Fitting ideals of a finitely generated module are defined here from a
list of generators, and the proposition of Chapter 2 on these ideals is stated here too. The
dimension formula uses Chapter 7, the completion comes from Chapter 8, and Hilbert polynomials come
from Chapter 9.

All the statements of the chapter with a label are stated here.
-/

namespace Math3.A7

universe u v w

/-! ### Section 12.1: flat ring homomorphisms -/

/-- A ring map `φ : A → B` is a flat ring homomorphism when `B`, with the action `a b = φ(a) b`, is
a flat `A`-module. We also say that `B` is flat over `A`.

In Lean: this is Mathlib's `RingHom.Flat`. For an `A`-algebra `B` with structure map `φ` it is the
same as `Module.Flat A B`, by `RingHom.flat_algebraMap_iff`. -/
@[book "def:flt-flat-hom"]
abbrev FltFlatHom {A : Type u} {B : Type v} [CommRing A] [CommRing B] (φ : A →+* B) : Prop :=
  φ.Flat

/-! ### Section 12.2: the ideal criterion -/

/-- The map `μ_I : I ⊗ M → M` with `μ_I(a ⊗ x) = a x`, for an ideal `I` of `A` and an `A`-module
`M`. -/
noncomputable def fltMu {A : Type u} (M : Type v) [CommRing A] [AddCommGroup M] [Module A M]
    (I : Ideal A) : TensorProduct A I M →ₗ[A] M :=
  TensorProduct.lift ((LinearMap.lsmul A M).comp I.subtype)

private theorem fltMu_tmul {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M] [Module A M]
    (I : Ideal A) (a : I) (x : M) : fltMu M I (a ⊗ₜ x) = (a : A) • x := by
  simp [fltMu]

/-- **Theorem (the ideal criterion).** For a module `M` over a ring `A` the following are
equivalent.

1. `M` is flat.
2. The map `μ_I : I ⊗ M → M`, `a ⊗ x ↦ a x`, is injective for every ideal `I` of `A`.
3. `μ_I` is injective for every finitely generated ideal `I` of `A`. -/
@[book "thm:flt-ideal-criterion"]
theorem flt_ideal_criterion (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M] [Module A M] :
    List.TFAE [Module.Flat A M,
      ∀ I : Ideal A, Function.Injective (fltMu M I),
      ∀ I : Ideal A, I.FG → Function.Injective (fltMu M I)] := by
  tfae_have 1 → 2 := by
    intro h I
    have h2 := (Module.Flat.iff_rTensor_injective' (R := A) (M := M)).mp h I
    have : fltMu M I = (TensorProduct.lid A M).toLinearMap ∘ₗ I.subtype.rTensor M := by
      ext a x
      simp [fltMu]
    rw [this]
    exact (TensorProduct.lid A M).injective.comp h2
  tfae_have 2 → 3 := fun h I _ => h I
  tfae_have 3 → 1 := fun h =>
    Module.Flat.iff_lift_lsmul_comp_subtype_injective.mpr fun I hI => h I hI
  tfae_finish

/-- **Proposition (flat means torsion-free over a Dedekind domain).** Let `A` be a Dedekind domain.
An `A`-module `M` is flat exactly when it has no torsion elements except `0`.

In Lean: an element `x` is a torsion element when `a x = 0` for some `a ≠ 0`. A field counts as a
Dedekind domain in Mathlib, and the statement holds for it too. -/
@[book "prop:flt-dedekind"]
theorem flt_dedekind (A : Type u) (M : Type v) [CommRing A] [IsDedekindDomain A] [AddCommGroup M]
    [Module A M] :
    Module.Flat A M ↔ ∀ x : M, (∃ a : A, a ≠ 0 ∧ a • x = 0) → x = 0 := by
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff]
  refine forall_congr' fun x => ?_
  rw [Submodule.mem_bot, Submodule.mem_torsion_iff]
  refine imp_congr_left ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, nonZeroDivisors.ne_zero a.2, ha⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, h⟩

/-! ### Section 12.3: the equational criterion -/

/-- Let `M` be an `A`-module, `a₁, …, aₙ ∈ A` and `x₁, …, xₙ ∈ M` with `∑ aᵢ xᵢ = 0`. This relation
is a trivial relation when there are `y₁, …, y_q ∈ M` and `bᵢⱼ ∈ A` with `xᵢ = ∑ⱼ bᵢⱼ yⱼ` for all
`i` and `∑ᵢ aᵢ bᵢⱼ = 0` for all `j`.

In Lean: this is Mathlib's `Module.IsTrivialRelation`. The equation `∑ aᵢ xᵢ = 0` is not a
hypothesis, because it follows from the condition. -/
@[book "def:flt-trivial-relation"]
abbrev FltTrivialRelation {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M] [Module A M]
    {n : ℕ} (a : Fin n → A) (x : Fin n → M) : Prop :=
  Module.IsTrivialRelation a x

/-- The relation of a trivial relation holds: `∑ aᵢ xᵢ = 0`. -/
theorem flt_trivial_relation_sum {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M]
    [Module A M] {n : ℕ} {a : Fin n → A} {x : Fin n → M} (h : FltTrivialRelation a x) :
    ∑ i, a i • x i = 0 :=
  Module.sum_smul_eq_zero_of_isTrivialRelation h

private theorem flt_matrix_relations
    {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M] [Module A M]
    (h : ∀ (n : ℕ) (a : Fin n → A) (x : Fin n → M), ∑ i, a i • x i = 0 → FltTrivialRelation a x)
    {n : ℕ} : ∀ (m : ℕ) (P : Matrix (Fin m) (Fin n) A) (x : Fin n → M),
      (∀ k, ∑ i, P k i • x i = 0) →
      ∃ (q : ℕ) (B : Matrix (Fin n) (Fin q) A) (y : Fin q → M),
        (∀ i, x i = ∑ j, B i j • y j) ∧ P * B = 0 := by
  intro m
  induction m with
  | zero =>
    intro P x _
    refine ⟨n, 1, x, fun i => ?_, ?_⟩
    · simp [Matrix.one_apply]
    · ext k
      exact k.elim0
  | succ m ih =>
    intro P x hx
    obtain ⟨q, B, y, hy, hB⟩ := ih (fun k => P k.castSucc) x (fun k => hx k.castSucc)
    have h1 : ∑ j, (∑ i, P (Fin.last m) i * B i j) • y j = 0 := by
      rw [← hx (Fin.last m)]
      simp_rw [Finset.sum_smul, hy, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm
    obtain ⟨r, C, z, hz, hC⟩ := h q _ y h1
    refine ⟨r, B * Matrix.of C, z, fun i => ?_, ?_⟩
    · rw [hy i]
      simp_rw [Matrix.mul_apply, Finset.sum_smul, hz, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm
    · rw [← Matrix.mul_assoc]
      ext k j
      refine Fin.lastCases ?_ (fun k => ?_) k
      · exact hC j
      · have h2 : ∀ l, (P * B) k.castSucc l = 0 := fun l => congrFun (congrFun hB k) l
        rw [Matrix.mul_apply]
        simp [h2]

/-- **Theorem (the equational criterion).** For an `A`-module `M` the following are equivalent.

1. `M` is flat.
2. Every relation in `M` is trivial.
3. Finitely many relations are trivial together: if `P` is an `m × n` matrix over `A` and `x ∈ Mⁿ`
   is a column with `P x = 0`, then `x = B y` for some `n × q` matrix `B` over `A` with `P B = 0`
   and some `y ∈ M^q`.

In Lean: a product of a matrix and a column in `M` is written with its entries. -/
@[book "thm:flt-equational"]
theorem flt_equational (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M] [Module A M] :
    List.TFAE [Module.Flat A M,
      ∀ (n : ℕ) (a : Fin n → A) (x : Fin n → M), ∑ i, a i • x i = 0 → FltTrivialRelation a x,
      ∀ (m n : ℕ) (P : Matrix (Fin m) (Fin n) A) (x : Fin n → M),
        (∀ k, ∑ i, P k i • x i = 0) →
        ∃ (q : ℕ) (B : Matrix (Fin n) (Fin q) A) (y : Fin q → M),
          (∀ i, x i = ∑ j, B i j • y j) ∧ P * B = 0] := by
  tfae_have 1 → 2 := fun h n a x hx => Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hx
  tfae_have 2 → 3 := fun h m n P x hx => flt_matrix_relations h m P x hx
  tfae_have 3 → 1 := by
    intro h
    refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hf => ?_
    obtain ⟨q, B, y, hy, hB⟩ := h 1 l (fun _ => f) x (fun _ => hf)
    exact ⟨q, B, y, hy, fun j => congrFun (congrFun hB 0) j⟩
  tfae_finish

/-- **Proposition (flat modules by construction).**

1. A direct limit of flat `A`-modules is flat.
2. If `M` is a flat `A`-module and `S ⊆ A` a multiplicative set, then `S⁻¹M` is a flat `A`-module.

In Lean: the direct limit is taken over a nonempty directed preordered set, as in the book's
definition of a direct limit. Part 2 also says that `S⁻¹M` is flat over `S⁻¹A`. -/
@[book "prop:flt-limits"]
theorem flt_limits (A : Type u) [CommRing A] :
    (∀ (ι : Type w) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] [DecidableEq ι] (G : ι → Type v)
      [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] (f : ∀ i j, i ≤ j → G i →ₗ[A] G j)
      [DirectedSystem G fun i j h => f i j h],
      (∀ i, Module.Flat A (G i)) → Module.Flat A (Module.DirectLimit G f)) ∧
    ∀ (M : Type v) [AddCommGroup M] [Module A M] (S : Submonoid A), Module.Flat A M →
      Module.Flat A (LocalizedModule S M) ∧
        Module.Flat (Localization S) (LocalizedModule S M) := by
  constructor
  · intro ι _ _ _ _ G _ _ f _ hG
    refine Module.Flat.of_forall_isTrivialRelation fun {l a x} hx => ?_
    have h1 : ∀ i : Fin l, ∃ (j : ι) (y : G j), Module.DirectLimit.of A ι G f j y = x i :=
      fun i => Module.DirectLimit.exists_of (x i)
    choose j y hy using h1
    obtain ⟨k, hk⟩ := Finite.exists_le j
    have h2 : Module.DirectLimit.of A ι G f k (∑ i, a i • f (j i) k (hk i) (y i)) = 0 := by
      rw [map_sum, ← hx]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, Module.DirectLimit.of_f, hy]
    obtain ⟨m, hkm, hm⟩ := Module.DirectLimit.of.zero_exact h2
    have h3 : ∑ i, a i • f k m hkm (f (j i) k (hk i) (y i)) = 0 := by
      rw [← hm, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul]
    have _ := hG m
    obtain ⟨q, b, z, hz, hb⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero h3
    refine ⟨q, b, fun s => Module.DirectLimit.of A ι G f m (z s), fun i => ?_, hb⟩
    rw [← hy i, ← Module.DirectLimit.of_f (hij := hk i), ← Module.DirectLimit.of_f (hij := hkm)]
    refine (congrArg (Module.DirectLimit.of A ι G f m) (hz i)).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul]
  · intro M _ _ S hM
    have h1 : Module.Flat (Localization S) (LocalizedModule S M) := inferInstance
    exact ⟨(Module.flat_iff_of_isLocalization (Localization S) S _).mp h1, h1⟩

/-! ### Section 12.4: flatness is local -/

/-- **Proposition (flatness is local).** For an `A`-module `M` the following are equivalent.

1. `M` is flat over `A`.
2. `M_p` is flat over `A_p` for every prime `p`.
3. `M_m` is flat over `A_m` for every maximal ideal `m`. -/
@[book "prop:flt-local"]
theorem flt_local (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M] [Module A M] :
    List.TFAE [Module.Flat A M,
      ∀ (p : Ideal A) [p.IsPrime],
        Module.Flat (Localization.AtPrime p) (LocalizedModule p.primeCompl M),
      ∀ (m : Ideal A) [m.IsMaximal],
        Module.Flat (Localization.AtPrime m) (LocalizedModule m.primeCompl M)] := by
  tfae_have 1 → 2 := fun h p _ => inferInstance
  tfae_have 2 → 3 := fun h m _ => h m
  tfae_have 3 → 1 := by
    intro h
    refine Module.flat_of_localized_maximal M fun m _ => ?_
    exact (Module.flat_iff_of_isLocalization (Localization.AtPrime m) m.primeCompl _).mp
      (h m)
  tfae_finish

private theorem flt_exists_basis
    {A : Type u} {M : Type v} [CommRing A] [IsLocalRing A] [AddCommGroup M]
    [Module A M] [Module.Finite A M] [Module.Flat A M] {ι : Type w} [Finite ι] (x : ι → M)
    (hx : Submodule.span A (Set.range x) = ⊤) :
    ∃ (r : ℕ) (a : Fin r → ι) (b : Module.Basis (Fin r) A M), ∀ i, b i = x (a i) := by
  have _ : Module.Free A M := Module.free_of_flat_of_isLocalRing
  have _ : Module.FinitePresentation A M := Module.finitePresentation_of_projective A M
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨κ, a, b, hb⟩ := Module.exists_basis_of_span_of_flat
    (fun i : ULift.{u} (Fin n) => x (e.symm i.down)) (by
      rw [← hx]
      congr 1
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨⟨e i⟩, by simp⟩)
  have _ : Finite κ := Module.Finite.finite_basis b
  obtain ⟨r, ⟨g⟩⟩ := Finite.exists_equiv_fin κ
  exact ⟨r, fun i => e.symm (a (g.symm i)).down, b.reindex g, fun i => by
    rw [Module.Basis.reindex_apply, hb]⟩

/-- **Theorem (finitely generated flat modules over a local ring are free).** Let `(A, m)` be a
local ring and `M` a finitely generated flat `A`-module. Then `M` is free, and every minimal
generating set of `M` is a basis. In particular every finitely presented flat module over a local
ring is free.

In Lean: a minimal generating set is a subset `s` of `M` that spans `M` while no proper subset of
`s` spans `M`. It is a basis when it is also linearly independent. A finitely presented module is
finitely generated, so the last sentence is a case of the first one. -/
@[book "thm:flt-local-free"]
theorem flt_local_free (A : Type u) (M : Type v) [CommRing A] [IsLocalRing A] [AddCommGroup M]
    [Module A M] [Module.Finite A M] [Module.Flat A M] :
    Module.Free A M ∧
    ∀ s : Set M, Submodule.span A s = ⊤ → (∀ t : Set M, t ⊂ s → Submodule.span A t ≠ ⊤) →
      LinearIndependent A ((↑) : s → M) := by
  refine ⟨Module.free_of_flat_of_isLocalRing, fun s hs hmin => ?_⟩
  obtain ⟨t, hts, htf, ht⟩ : ∃ t : Set M, t ⊆ s ∧ t.Finite ∧ Submodule.span A t = ⊤ := by
    have h1 : (Submodule.span A s).FG := hs ▸ Module.Finite.fg_top
    obtain ⟨t, h2, h3⟩ := Submodule.fg_span_iff_fg_span_finset_subset s |>.mp h1
    exact ⟨t, h2, t.finite_toSet, by rw [← h3, hs]⟩
  have hst : t = s := by
    by_contra h
    exact hmin t (hts.ssubset_of_ne h) ht
  subst hst
  have _ : Finite t := htf
  obtain ⟨r, a, b, hb⟩ := flt_exists_basis (A := A) ((↑) : t → M) (by rw [Subtype.range_coe, ht])
  have h1 : Set.range b = t := by
    by_contra h
    refine hmin (Set.range b) (LE.le.ssubset_of_ne ?_ h) b.span_eq
    rintro _ ⟨i, rfl⟩
    rw [hb]
    exact (a i).2
  have h2 := b.linearIndependent.linearIndepOn_id
  rw [h1] at h2
  exact h2

/-- An `A`-module `M` is a locally free module when `M_p` is a free `A_p`-module for every prime
`p`. -/
@[book "def:flt-locally-free"]
def FltLocallyFree (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M] [Module A M] : Prop :=
  ∀ (p : Ideal A) [p.IsPrime],
    Module.Free (Localization.AtPrime p) (LocalizedModule p.primeCompl M)

/-- An `A`-module `M` is locally free of rank `r` when `M_p ≅ A_p ^ r` for every prime `p`. -/
@[book "def:flt-locally-free"]
def FltLocallyFreeRank (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M] [Module A M]
    (r : ℕ) : Prop :=
  ∀ (p : Ideal A) [p.IsPrime],
    Nonempty (LocalizedModule p.primeCompl M ≃ₗ[Localization.AtPrime p]
      (Fin r → Localization.AtPrime p))

/-- The ideal generated by the `e × e` minors of all relations among the elements `x₁, …, xₙ` of an
`A`-module. A relation is a row `u` with `∑ uₖ xₖ = 0`, and a minor takes `e` relations and `e`
columns. -/
def fltMinors (A : Type u) {M : Type v} [CommRing A] [AddCommGroup M] [Module A M] {n : ℕ}
    (x : Fin n → M) (e : ℕ) : Ideal A :=
  Ideal.span {d | ∃ (u : Fin e → Fin n → A) (c : Fin e → Fin n),
    (∀ i, ∑ k, u i k • x k = 0) ∧ d = Matrix.det (Matrix.of fun i l => u i (c l))}

/-- The Fitting ideal `Fitt_j(M)` computed with the generators `x₁, …, xₙ` of `M`: the ideal
generated by the `(n - j) × (n - j)` minors of the relations among the `xₖ`. It is `A` for `j ≥ n`,
and it is defined for every integer `j`. -/
def fltFitting (A : Type u) {M : Type v} [CommRing A] [AddCommGroup M] [Module A M] {n : ℕ}
    (x : Fin n → M) (j : ℤ) : Ideal A :=
  fltMinors A x ((n : ℤ) - j).toNat

/-- `Fitt_{-1}(M) = 0`, as the book puts it. -/
theorem flt_fitting_neg_one {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → M) : fltFitting A x (-1 : ℤ) = ⊥ := by
  have h1 : ((n : ℤ) - (-1)).toNat = n + 1 := by omega
  rw [fltFitting, h1, fltMinors, Ideal.span_eq_bot]
  rintro d ⟨u, c, -, rfl⟩
  obtain ⟨i, j, hij, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  exact Matrix.det_zero_of_column_eq hij fun k => by simp [hc]

private theorem flt_minors_zero {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → M) : fltMinors A x 0 = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩)

/-- A splitting of the indices `1, …, n` that starts with an injective map from `s` indices. -/
theorem flt_split {n r s : ℕ} (hn : r + s = n) (c : Fin s → Fin n) (hc : Function.Injective c) :
    ∃ e : Fin r ⊕ Fin s ≃ Fin n, ∀ l, e (Sum.inr l) = c l := by
  classical
  have h1 : Fintype.card {k // k ∉ Set.range c} = r := by
    have h2 := Fintype.card_subtype_compl (fun k => k ∈ Set.range c)
    have h3 : Fintype.card {k // k ∈ Set.range c} = s := by
      refine (Fintype.card_congr (Equiv.ofInjective c hc)).symm.trans ?_
      exact Fintype.card_fin s
    rw [h3, Fintype.card_fin] at h2
    rw [h2]
    omega
  let f : Fin r ≃ {k // k ∉ Set.range c} := (Fintype.equivFinOfCardEq h1).symm
  refine ⟨((Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.ofInjective c hc) f)).trans
    (Equiv.sumCompl fun k => k ∈ Set.range c), fun l => ?_⟩
  simp

private theorem flt_minors_of_basis
    {R : Type u} {N : Type v} [CommRing R] [AddCommGroup N] [Module R N]
    {n r s : ℕ} (x : Fin n → N) (e : Fin s ⊕ Fin r ≃ Fin n) (b : Module.Basis (Fin r) R N)
    (hb : ∀ i, b i = x (e (Sum.inr i))) :
    fltMinors R x s = ⊤ ∧ fltMinors R x (s + 1) = ⊥ := by
  let g : Fin s → Fin r → R := fun l i => b.repr (x (e (Sum.inl l))) i
  have hg : ∀ l, x (e (Sum.inl l)) = ∑ i, g l i • x (e (Sum.inr i)) := by
    intro l
    simp_rw [← hb]
    exact (b.sum_repr _).symm
  let U : Fin s → Fin n → R := fun l k =>
    Sum.elim (fun l' => if l = l' then 1 else 0) (fun i => -g l i) (e.symm k)
  have hUl : ∀ l l', U l (e (Sum.inl l')) = if l = l' then 1 else 0 := by
    intro l l'
    simp [U]
  have hUr : ∀ l i, U l (e (Sum.inr i)) = -g l i := by
    intro l i
    simp [U]
  constructor
  · rw [Ideal.eq_top_iff_one]
    refine Ideal.subset_span ⟨U, fun l => e (Sum.inl l), fun l => ?_, ?_⟩
    · rw [← e.sum_comp, Fintype.sum_sum_type]
      simp_rw [hUl, hUr]
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        neg_smul, Finset.sum_neg_distrib]
      rw [← hg l, add_neg_cancel]
    · have h1 : (Matrix.of fun i l => U i (e (Sum.inl l))) = 1 := by
        ext i l
        rw [Matrix.of_apply, hUl, Matrix.one_apply]
      rw [h1, Matrix.det_one]
  · rw [fltMinors, Ideal.span_eq_bot]
    rintro d ⟨V, c, hV, rfl⟩
    have h1 : ∀ m k, V m k = ∑ l, V m (e (Sum.inl l)) * U l k := by
      intro m k
      have h2 := hV m
      rw [← e.sum_comp, Fintype.sum_sum_type] at h2
      simp_rw [hg, Finset.smul_sum, smul_smul] at h2
      rw [Finset.sum_comm, ← Finset.sum_add_distrib] at h2
      simp_rw [← Finset.sum_smul, ← add_smul, ← hb] at h2
      have h3 := Fintype.linearIndependent_iff.mp b.linearIndependent _ h2
      obtain ⟨t, rfl⟩ := e.surjective k
      rcases t with l' | i
      · simp_rw [hUl]
        simp
      · simp_rw [hUr, mul_neg, Finset.sum_neg_distrib]
        exact eq_neg_of_add_eq_zero_right (h3 i)
    let V' : Matrix (Fin (s + 1)) (Fin (s + 1)) R :=
      Matrix.of fun m => Fin.snoc (fun l => V m (e (Sum.inl l))) 0
    let U' : Matrix (Fin (s + 1)) (Fin (s + 1)) R :=
      Matrix.of (Fin.snoc (fun l j => U l (c j)) 0)
    have h4 : (Matrix.of fun i l => V i (c l)) = V' * U' := by
      ext i j
      rw [Matrix.of_apply, h1, Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp [V', U']
    rw [h4, Matrix.det_mul, Matrix.det_eq_zero_of_column_eq_zero (Fin.last s), zero_mul]
    intro i
    simp [V']

/-- If a minor of the relations with the columns `c` is a unit, then the other generators are
enough. -/
private theorem flt_span_of_minors {R : Type u} {N : Type v} [CommRing R] [AddCommGroup N]
    [Module R N] {n r s : ℕ} (x : Fin n → N) (hx : Submodule.span R (Set.range x) = ⊤)
    (e : Fin r ⊕ Fin s ≃ Fin n) (u : Fin s → Fin n → R) (c : Fin s → Fin n)
    (he : ∀ l, e (Sum.inr l) = c l) (hu : ∀ i, ∑ k, u i k • x k = 0)
    (hd : IsUnit (Matrix.det (Matrix.of fun i l => u i (c l)))) :
    ⊤ ≤ Submodule.span R (Set.range fun i => x (e (Sum.inl i))) := by
  classical
  rw [← hx, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  obtain ⟨t, rfl⟩ := e.surjective k
  rcases t with i | l
  · exact Submodule.subset_span ⟨i, rfl⟩
  · let W : Matrix (Fin s) (Fin s) R := Matrix.of fun i l => u i (c l)
    have h3 : ∀ i, ∑ l, W i l • x (c l) ∈
        Submodule.span R (Set.range fun i => x (e (Sum.inl i))) := by
      intro i
      have h4 := hu i
      rw [← e.sum_comp, Fintype.sum_sum_type] at h4
      simp_rw [he] at h4
      change ∑ l, u i (c l) • x (c l) ∈ _
      rw [eq_neg_of_add_eq_zero_right h4]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    have h5 : x (c l) = ∑ i, W⁻¹ l i • ∑ l', W i l' • x (c l') := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul W hd,
        Matrix.one_apply]
      simp
    change x (e (Sum.inr l)) ∈ _
    rw [he, h5]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h3 i)

/-- Over a local ring, if the minors generate the unit ideal, then one of them is a unit. -/
private theorem flt_unit_minor {R : Type u} {N : Type v} [CommRing R] [IsLocalRing R]
    [AddCommGroup N] [Module R N] {n s : ℕ} (x : Fin n → N) (h1 : fltMinors R x s = ⊤) :
    ∃ (u : Fin s → Fin n → R) (c : Fin s → Fin n), Function.Injective c ∧
      (∀ i, ∑ k, u i k • x k = 0) ∧ IsUnit (Matrix.det (Matrix.of fun i l => u i (c l))) := by
  obtain ⟨u, c, hu, hd⟩ : ∃ (u : Fin s → Fin n → R) (c : Fin s → Fin n),
      (∀ i, ∑ k, u i k • x k = 0) ∧ IsUnit (Matrix.det (Matrix.of fun i l => u i (c l))) := by
    by_contra h
    push Not at h
    refine (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (h1 ▸ ?_))
    refine Ideal.span_le.mpr ?_
    rintro d ⟨u, c, hu, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).mpr (h u c hu)
  refine ⟨u, c, fun i j hij => ?_, hu, hd⟩
  by_contra hne
  rw [Matrix.det_zero_of_column_eq hne fun k => by simp [hij]] at hd
  exact not_isUnit_zero hd

private theorem flt_basis_of_minors {R : Type u} {N : Type v} [CommRing R] [IsLocalRing R]
    [AddCommGroup N] [Module R N] {n r s : ℕ} (hn : r + s = n) (x : Fin n → N)
    (hx : Submodule.span R (Set.range x) = ⊤) (h1 : fltMinors R x s = ⊤)
    (h2 : fltMinors R x (s + 1) = ⊥) : Nonempty (N ≃ₗ[R] (Fin r → R)) := by
  classical
  obtain ⟨u, c, hc, hu, hd⟩ := flt_unit_minor x h1
  obtain ⟨e, he⟩ := flt_split hn c hc
  have hli : LinearIndependent R fun i => x (e (Sum.inl i)) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg i0 => ?_
    let v : Fin n → R := fun k => Sum.elim g (fun _ => 0) (e.symm k)
    have hv : ∑ k, v k • x k = 0 := by
      rw [← e.sum_comp, Fintype.sum_sum_type]
      simpa [v] using hg
    let u' : Fin (s + 1) → Fin n → R := Fin.snoc u v
    let c' : Fin (s + 1) → Fin n := Fin.snoc c (e (Sum.inl i0))
    have h3 : Matrix.det (Matrix.of fun i l => u' i (c' l)) = 0 := by
      have h4 : Matrix.det (Matrix.of fun i l => u' i (c' l)) ∈ fltMinors R x (s + 1) := by
        refine Ideal.subset_span ⟨u', c', fun i => ?_, rfl⟩
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa [u'] using hv
        · simpa [u'] using hu i
      rw [h2] at h4
      exact h4
    rw [Matrix.det_succ_row _ (Fin.last s), Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add]
      at h3
    · have h5 : (Matrix.of fun i l => u' i (c' l)).submatrix (Fin.last s).succAbove
          (Fin.last s).succAbove = Matrix.of fun i l => u i (c l) := by
        ext i l
        simp [u', c']
      rw [h5, hd.mul_left_eq_zero] at h3
      have h6 : IsUnit ((-1 : R) ^ ((Fin.last s : ℕ) + (Fin.last s : ℕ))) :=
        (isUnit_one.neg).pow _
      rw [h6.mul_right_eq_zero] at h3
      simpa [u', c', v] using h3
    · intro l _
      have h7 : v (c l) = 0 := by
        rw [← he l]
        simp [v]
      simp [u', c', h7]
  exact ⟨(Module.Basis.mk hli (flt_span_of_minors x hx e u c he hu hd)).equivFun⟩

private theorem flt_local_fitting {R : Type u} {N : Type v} [CommRing R] [IsLocalRing R]
    [AddCommGroup N] [Module R N] {n : ℕ} (r : ℕ) (x : Fin n → N)
    (hx : Submodule.span R (Set.range x) = ⊤) :
    Nonempty (N ≃ₗ[R] (Fin r → R)) ↔
      fltFitting R x (r : ℤ) = ⊤ ∧ fltFitting R x ((r : ℤ) - 1) = ⊥ := by
  constructor
  · rintro ⟨f⟩
    have _ : Module.Free R N := Module.Free.of_equiv f.symm
    have _ : Module.Finite R N := Module.Finite.equiv f.symm
    obtain ⟨r', a, b, hb⟩ := flt_exists_basis x hx
    obtain rfl : r = r' := by
      simpa using Fintype.card_congr
        ((Module.Basis.ofEquivFun f).indexEquiv b)
    have ha : Function.Injective a := by
      intro i j hij
      exact b.injective (by rw [hb, hb, hij])
    have hr : r ≤ n := by simpa using Fintype.card_le_of_injective a ha
    obtain ⟨e, he⟩ := flt_split (r := n - r) (by omega) a ha
    have h1 := flt_minors_of_basis x e b fun i => by rw [he, hb]
    have h2 : ((n : ℤ) - r).toNat = n - r := by omega
    have h3 : ((n : ℤ) - (r - 1)).toNat = n - r + 1 := by omega
    rwa [fltFitting, fltFitting, h2, h3]
  · rintro ⟨h1, h2⟩
    have hr : r ≤ n := by
      by_contra h
      have h3 : ((n : ℤ) - (r - 1)).toNat = 0 := by omega
      rw [fltFitting, h3, flt_minors_zero] at h2
      exact top_ne_bot h2
    have h2' : ((n : ℤ) - r).toNat = n - r := by omega
    have h3 : ((n : ℤ) - (r - 1)).toNat = n - r + 1 := by omega
    rw [fltFitting, h2'] at h1
    rw [fltFitting, h3] at h2
    exact flt_basis_of_minors (by omega) x hx h1 h2

private theorem flt_minors_map {A : Type u} {M : Type v} [CommRing A] [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → M) (e : ℕ) (S : Submonoid A) :
    fltMinors (Localization S) (fun i => LocalizedModule.mkLinearMap S M (x i)) e =
      (fltMinors A x e).map (algebraMap A (Localization S)) := by
  apply le_antisymm
  · refine Ideal.span_le.mpr ?_
    rintro d ⟨u, c, hu, rfl⟩
    obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finite S
      (fun p : Fin e × Fin n => u p.1 p.2)
    choose w hw using ht
    have h1 : ∀ i, ∃ s : S, (s : A) • ∑ k, w (i, k) • x k = 0 := by
      intro i
      have h2 : LocalizedModule.mkLinearMap S M (∑ k, w (i, k) • x k) = 0 := by
        rw [map_sum]
        have h3 : ∀ k, LocalizedModule.mkLinearMap S M (w (i, k) • x k) =
            (t : A) • (u i k • LocalizedModule.mkLinearMap S M (x k)) := by
          intro k
          rw [map_smul, ← algebraMap_smul (Localization S) (w (i, k)), hw (i, k), smul_assoc]
        simp_rw [h3, ← Finset.smul_sum, hu i, smul_zero]
      obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff S (LocalizedModule.mkLinearMap S M)).mp h2
      exact ⟨s, hs⟩
    choose s hs using h1
    let W : Matrix (Fin e) (Fin e) A := Matrix.of fun i l => (s i : A) * w (i, c l)
    have h4 : W.det ∈ fltMinors A x e := by
      refine Ideal.subset_span ⟨fun i k => (s i : A) * w (i, k), c, fun i => ?_, rfl⟩
      simp_rw [mul_smul, ← Finset.smul_sum]
      exact hs i
    have h5 := Ideal.mem_map_of_mem (algebraMap A (Localization S)) h4
    have h6 : algebraMap A (Localization S) W.det =
        (∏ i, algebraMap A (Localization S) ((s i : A) * t)) *
          Matrix.det (Matrix.of fun i l => u i (c l)) := by
      rw [RingHom.map_det, ← Matrix.det_mul_column]
      congr 1
      ext i l
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, W, map_mul, hw]
      rw [Algebra.smul_def, mul_assoc]
    rw [h6] at h5
    refine (Ideal.unit_mul_mem_iff_mem _ ?_).mp h5
    refine IsUnit.prod_univ_iff.mpr fun i => ?_
    exact IsLocalization.map_units (Localization S) (s i * t)
  · refine Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_)
    rintro d ⟨u, c, hu, rfl⟩
    refine Ideal.subset_span ⟨fun i k => algebraMap A _ (u i k), c, fun i => ?_, ?_⟩
    · simp_rw [algebraMap_smul, ← map_smul, ← map_sum, hu i, map_zero]
    · rw [RingHom.map_det]
      rfl

/-- **Proposition (flat, projective and locally free).** For a finitely presented `A`-module `M` the
following are equivalent.

1. `M` is flat.
2. `M` is projective.
3. `M` is locally free.

Let `r ≥ 0`, and put `Fitt_{-1}(M) = 0`. A finitely generated `A`-module `M` is locally free of rank
`r` exactly when `Fitt_r(M) = A` and `Fitt_{r-1}(M) = 0`.

In Lean: Mathlib has no Fitting ideals of a module, so they are defined here from a list of
generators `x₁, …, xₙ` of `M`, and the statement holds for every such list. With this definition
`Fitt_{-1}(M) = 0` is a fact (`flt_fitting_neg_one`). -/
@[book "prop:flt-projective"]
theorem flt_projective (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M] [Module A M] :
    (Module.FinitePresentation A M →
      List.TFAE [Module.Flat A M, Module.Projective A M, FltLocallyFree A M]) ∧
    ∀ (n : ℕ) (x : Fin n → M), Submodule.span A (Set.range x) = ⊤ → ∀ r : ℕ,
      (FltLocallyFreeRank A M r ↔
        fltFitting A x (r : ℤ) = ⊤ ∧ fltFitting A x ((r : ℤ) - 1) = ⊥) := by
  constructor
  · intro _
    tfae_have 1 → 2 := fun _ => Module.Flat.projective_of_finitePresentation
    tfae_have 2 → 3 := by
      intro _ p _
      have _ : Module.Finite (Localization.AtPrime p) (LocalizedModule p.primeCompl M) :=
        inferInstance
      exact Module.free_of_flat_of_isLocalRing
    tfae_have 3 → 1 := by
      intro h
      have h1 := (flt_local A M).out 1 2
      refine h1.mpr fun p _ => ?_
      have _ := h p
      infer_instance
    tfae_finish
  · intro n x hx r
    have key : ∀ (p : Ideal A) [p.IsPrime],
        Nonempty (LocalizedModule p.primeCompl M ≃ₗ[Localization.AtPrime p]
          (Fin r → Localization.AtPrime p)) ↔
        (fltFitting A x (r : ℤ)).map (algebraMap A (Localization.AtPrime p)) = ⊤ ∧
          (fltFitting A x ((r : ℤ) - 1)).map (algebraMap A (Localization.AtPrime p)) = ⊥ := by
      intro p _
      have h1 := span_eq_top_of_isLocalizedModule (Localization.AtPrime p) p.primeCompl
        (LocalizedModule.mkLinearMap p.primeCompl M) hx
      rw [← Set.range_comp] at h1
      refine (flt_local_fitting r _ h1).trans ?_
      rw [fltFitting, fltFitting, fltFitting, fltFitting]
      exact Iff.of_eq (congrArg₂ (fun I J => I = ⊤ ∧ J = ⊥) (flt_minors_map x _ _)
        (flt_minors_map x _ _))
    constructor
    · intro h
      constructor
      · refine Ideal.eq_of_localization_maximal fun p hp => ?_
        rw [((key p).mp (h p)).1, Ideal.map_top]
      · refine Ideal.eq_of_localization_maximal fun p hp => ?_
        rw [((key p).mp (h p)).2, Ideal.map_bot]
    · rintro ⟨h1, h2⟩ p _
      refine (key p).mpr ?_
      rw [h1, h2, Ideal.map_top, Ideal.map_bot]
      exact ⟨rfl, rfl⟩

/-- Over a local ring, a module with the generators `x₁, …, xₙ` is generated by `j` elements if and
only if the Fitting ideal with the number `j` is the unit ideal. -/
private theorem flt_generators_local {R : Type u} {N : Type v} [CommRing R] [IsLocalRing R]
    [AddCommGroup N] [Module R N] {n : ℕ} (x : Fin n → N)
    (hx : Submodule.span R (Set.range x) = ⊤) (j : ℕ) :
    (∃ y : Fin j → N, Submodule.span R (Set.range y) = ⊤) ↔ fltFitting R x (j : ℤ) = ⊤ := by
  classical
  have hj : ((n : ℤ) - j).toNat = n - j := by omega
  rw [fltFitting, hj]
  constructor
  · rintro ⟨y, hy⟩
    have _ : Module.Finite R N := ⟨⟨Finset.univ.image x, by simpa using hx⟩⟩
    let k := IsLocalRing.ResidueField R
    have hspan : ∀ {ι : Type} (z : ι → N), Submodule.span R (Set.range z) = ⊤ →
        Submodule.span k (Set.range fun i => (1 : k) ⊗ₜ[R] z i) = ⊤ := by
      intro ι z hz
      have h1 := Submodule.baseChange_span (R := R) (A := k) (Set.range z)
      rw [hz, Submodule.baseChange_top, ← Set.range_comp] at h1
      exact h1.symm
    obtain ⟨κ, a, ha, hspa, hli⟩ :=
      exists_linearIndependent' k fun i => (1 : k) ⊗ₜ[R] x i
    have _ : Finite κ := Finite.of_injective a ha
    have _ : Fintype κ := Fintype.ofFinite κ
    rw [hspan x hx] at hspa
    let b := Module.Basis.mk hli hspa.ge
    have hcard : Fintype.card κ ≤ j := by
      have h1 := finrank_range_le_card (R := k) fun i => (1 : k) ⊗ₜ[R] y i
      rw [Set.finrank, hspan y hy, finrank_top, Module.finrank_eq_card_basis b,
        Fintype.card_fin] at h1
      exact h1
    have hgen := IsLocalRing.span_eq_top_of_tmul_eq_basis (x ∘ a) b fun i => by
      rw [Module.Basis.mk_apply]
      rfl
    have hT : n - j ≤ Fintype.card {i // i ∉ Set.range a} := by
      have h1 := Fintype.card_subtype_compl fun i => i ∈ Set.range a
      have h2 : Fintype.card {i // i ∈ Set.range a} = Fintype.card κ :=
        (Fintype.card_congr (Equiv.ofInjective a ha)).symm
      rw [h2, Fintype.card_fin] at h1
      rw [h1]
      omega
    obtain ⟨c⟩ : Nonempty (Fin (n - j) ↪ {i // i ∉ Set.range a}) :=
      Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
    have hg : ∀ l, ∃ g : κ → R, ∑ i, g i • x (a i) = x (c l) := fun l =>
      (Submodule.mem_span_range_iff_exists_fun R).mp (hgen ▸ Submodule.mem_top)
    choose g hg using hg
    rw [Ideal.eq_top_iff_one]
    refine Ideal.subset_span ⟨fun l => Pi.single (c l).1 1 - ∑ i, g l i • Pi.single (a i) 1,
      fun l => (c l).1, fun l => ?_, ?_⟩
    · have h1 : Fintype.linearCombination R x
          (Pi.single (c l).1 1 - ∑ i, g l i • Pi.single (a i) 1) = 0 := by
        rw [map_sub, map_sum]
        simp only [map_smul, Fintype.linearCombination_apply_single, one_smul]
        rw [hg, sub_self]
      exact h1
    · have h1 : (Matrix.of fun i l => (Pi.single (c i).1 (1 : R) -
          ∑ k, g i k • Pi.single (a k) (1 : R) : Fin n → R) (c l).1) = 1 := by
        ext i l
        have h2 : ∑ k, (g i k • Pi.single (a k) (1 : R) : Fin n → R) (c l).1 = 0 :=
          Finset.sum_eq_zero fun k _ => by
            have h3 : (c l).1 ≠ a k := fun h => (c l).2 ⟨k, h.symm⟩
            rw [Pi.smul_apply, Pi.single_eq_of_ne h3, smul_zero]
        rw [Matrix.of_apply, Pi.sub_apply, Finset.sum_apply, h2, sub_zero]
        simp [Matrix.one_apply, Pi.single_apply, Subtype.ext_iff.symm, eq_comm]
      rw [h1, Matrix.det_one]
  · intro h
    obtain ⟨u, c, hc, hu, hd⟩ := flt_unit_minor x h
    have hn : n - (n - j) + (n - j) = n := by omega
    obtain ⟨e, he⟩ := flt_split hn c hc
    have h1 := flt_span_of_minors x hx e u c he hu hd
    have h2 : n - (n - j) ≤ j := by omega
    refine ⟨fun i => if h : i.1 < n - (n - j) then x (e (Sum.inl ⟨i, h⟩)) else 0,
      top_le_iff.mp (h1.trans (Submodule.span_mono ?_))⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i, i.2.trans_le h2⟩, dite_eq_left i.2⟩

/-- **Proposition (Fitting ideals count local generators), from Chapter 2.** Let `M` be a finitely
generated `A`-module, `p` a prime and `j ≥ 0`. Then `M_p` is generated by `j` elements exactly when
`Fitt_j(M) ⊄ p`.

In Lean: the statement holds for every list of generators `x₁, …, xₙ` of `M`, from which the Fitting
ideal is computed. The statement is here and not in the module of Chapter 2, because the Fitting
ideals are defined in this module. -/
@[book "prop:lclz-fitting-generators"]
theorem flt_fitting_generators (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M] [Module A M]
    {n : ℕ} (x : Fin n → M) (hx : Submodule.span A (Set.range x) = ⊤) (p : Ideal A) [p.IsPrime]
    (j : ℕ) :
    (∃ y : Fin j → LocalizedModule p.primeCompl M,
      Submodule.span (Localization.AtPrime p) (Set.range y) = ⊤) ↔
        ¬ fltFitting A x (j : ℤ) ≤ p := by
  have h1 := span_eq_top_of_isLocalizedModule (Localization.AtPrime p) p.primeCompl
    (LocalizedModule.mkLinearMap p.primeCompl M) hx
  rw [← Set.range_comp] at h1
  refine (flt_generators_local _ h1 j).trans ?_
  have h2 : fltFitting (Localization.AtPrime p)
      (LocalizedModule.mkLinearMap p.primeCompl M ∘ x) (j : ℤ) =
        (fltFitting A x (j : ℤ)).map (algebraMap A (Localization.AtPrime p)) :=
    flt_minors_map x _ _
  rw [h2, ← not_iff_not, not_not, ← ne_eq,
    IsLocalization.map_algebraMap_ne_top_iff_disjoint p.primeCompl]
  constructor
  · intro h a ha
    by_contra hp
    exact Set.disjoint_left.mp h hp ha
  · exact fun h => Set.disjoint_left.mpr fun a ha hI => ha (h hI)

/-! ### Section 12.5: faithful flatness -/

/-- **Proposition (flatness and change of rings).** Let `φ : A → B` be a ring map.

1. If `M` is a flat `A`-module, then `B ⊗ M` is a flat `B`-module. So if `A → C` is a flat ring
   map, then `B → B ⊗ C` is flat.
2. If `φ` is flat and `X` is a flat `B`-module, then `X` is a flat `A`-module. So a composition of
   flat ring maps is flat.
3. If `φ` is flat, `q` is a prime of `B` and `p = φ⁻¹(q)`, then the local homomorphism
   `A_p → B_q` is flat.

In Lean: in the parts on modules and on tensor products `B` is an `A`-algebra and `φ` is its
structure map. An `A`-module structure on `X` that comes from `φ` is given by `IsScalarTower`. -/
@[book "prop:flt-base-change"]
theorem flt_base_change (A : Type u) (B : Type v) [CommRing A] [CommRing B] :
    (∀ [Algebra A B],
      (∀ (M : Type w) [AddCommGroup M] [Module A M], Module.Flat A M →
        Module.Flat B (TensorProduct A B M)) ∧
      (∀ (C : Type w) [CommRing C] [Algebra A C], FltFlatHom (algebraMap A C) →
        FltFlatHom (algebraMap B (TensorProduct A B C))) ∧
      ∀ (X : Type w) [AddCommGroup X] [Module A X] [Module B X] [IsScalarTower A B X],
        FltFlatHom (algebraMap A B) → Module.Flat B X → Module.Flat A X) ∧
    (∀ (C : Type w) [CommRing C] (φ : A →+* B) (ψ : B →+* C),
      FltFlatHom φ → FltFlatHom ψ → FltFlatHom (ψ.comp φ)) ∧
    ∀ (φ : A →+* B) (q : Ideal B) [q.IsPrime], FltFlatHom φ →
      FltFlatHom (Localization.localRingHom (q.comap φ) q φ rfl) := by
  refine ⟨fun {_} => ⟨fun M _ _ _ => inferInstance, fun C _ _ h => ?_, fun X _ _ _ _ h _ => ?_⟩,
    fun C _ φ ψ h1 h2 => h1.comp h2, fun φ q _ h => h.localRingHom q _ rfl⟩
  · have _ : Module.Flat A C := RingHom.flat_algebraMap_iff.mp h
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  · have _ : Module.Flat A B := RingHom.flat_algebraMap_iff.mp h
    exact Module.Flat.trans A B X

/-- An `A`-module `M` is a faithfully flat module when it is flat and `N ⊗ M ≠ 0` for every
`A`-module `N ≠ 0`.

In Lean: this is Mathlib's `Module.FaithfullyFlat`, which asks `m M ≠ M` for every maximal ideal `m`
in place of the condition on `N`. The two are equivalent, by `flt_faithfully_flat_iff`. -/
@[book "def:flt-faithfully-flat"]
abbrev FltFaithfullyFlat (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M] [Module A M] :
    Prop :=
  Module.FaithfullyFlat A M

/-- A ring map `A → B` is faithfully flat when `B` is a faithfully flat `A`-module.

In Lean: this is Mathlib's `RingHom.FaithfullyFlat`. -/
@[book "def:flt-faithfully-flat"]
abbrev FltFaithfullyFlatHom {A : Type u} {B : Type v} [CommRing A] [CommRing B] (φ : A →+* B) :
    Prop :=
  φ.FaithfullyFlat

/-- An `A`-module `M` is faithfully flat exactly when it is flat and `N ⊗ M ≠ 0` for every
`A`-module `N ≠ 0`. This is the book's definition. -/
theorem flt_faithfully_flat_iff (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M]
    [Module A M] :
    FltFaithfullyFlat A M ↔ Module.Flat A M ∧
      ∀ (N : Type max u v) [AddCommGroup N] [Module A N],
        Nontrivial N → Nontrivial (TensorProduct A N M) :=
  Module.FaithfullyFlat.iff_flat_and_rTensor_faithful A M

/-- **Proposition (tests for faithful flatness).** For a flat `A`-module `M` the following are
equivalent.

1. `M` is faithfully flat.
2. `m M ≠ M` for every maximal ideal `m` of `A`.
3. A sequence `N' → N → N''` of `A`-modules with maps `f` and `g` is exact at `N` whenever
   `N' ⊗ M → N ⊗ M → N'' ⊗ M` is exact.

In Lean: the modules in part 3 lie in a universe that contains those of `A` and `M`. -/
@[book "prop:flt-faithful-module"]
theorem flt_faithful_module (A : Type u) (M : Type v) [CommRing A] [AddCommGroup M] [Module A M]
    [Module.Flat A M] :
    List.TFAE [FltFaithfullyFlat A M,
      ∀ (m : Ideal A) [m.IsMaximal], m • (⊤ : Submodule A M) ≠ ⊤,
      ∀ (N' N N'' : Type max u v) [AddCommGroup N'] [AddCommGroup N] [AddCommGroup N'']
        [Module A N'] [Module A N] [Module A N''] (f : N' →ₗ[A] N) (g : N →ₗ[A] N''),
        Function.Exact (f.rTensor M) (g.rTensor M) → Function.Exact f g] := by
  tfae_have 1 → 2 := fun h m hm =>
    ((Module.FaithfullyFlat.iff_flat_and_proper_ideal A M).mp h).2 m hm.ne_top
  tfae_have 2 → 1 := fun h => ⟨fun {m} hm => h m⟩
  tfae_have 1 → 3 := fun h N' N N'' _ _ _ _ _ _ f g hfg =>
    Module.FaithfullyFlat.rTensor_reflects_exact A M f g hfg
  tfae_have 3 → 1 := fun h =>
    (Module.FaithfullyFlat.iff_exact_iff_rTensor_exact A M).mpr fun f g =>
      ⟨fun hfg => Module.Flat.rTensor_exact M hfg, h _ _ _ f g⟩
  tfae_finish

/-- **Theorem (faithfully flat ring maps).** For a flat ring map `φ : A → B` the following are
equivalent.

1. `φ` is faithfully flat.
2. `m B ≠ B` for every maximal ideal `m` of `A`.
3. `φ* : Spec B → Spec A` is surjective. -/
@[book "thm:flt-faithful"]
theorem flt_faithful {A : Type u} {B : Type v} [CommRing A] [CommRing B] (φ : A →+* B)
    (hφ : FltFlatHom φ) :
    List.TFAE [FltFaithfullyFlatHom φ,
      ∀ (m : Ideal A) [m.IsMaximal], m.map φ ≠ ⊤,
      Function.Surjective (PrimeSpectrum.comap φ)] := by
  tfae_have 1 ↔ 3 := by
    rw [FltFaithfullyFlatHom, RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
    exact and_iff_right hφ
  tfae_have 3 → 2 := by
    intro h m hm
    obtain ⟨q, hq⟩ := h ⟨m, hm.isPrime⟩
    refine ne_top_of_le_ne_top q.2.ne_top (Ideal.map_le_iff_le_comap.mpr ?_)
    exact (congrArg PrimeSpectrum.asIdeal hq).ge
  tfae_have 2 → 1 := by
    intro h
    let _ := φ.toAlgebra
    have _ : Module.Flat A B := hφ
    have h5 : ∀ (m : Ideal A) [m.IsMaximal], m • (⊤ : Submodule A B) ≠ ⊤ := by
      intro m _ hm
      rw [Ideal.smul_top_eq_map] at hm
      exact h m ((Submodule.restrictScalars_eq_top_iff A B B).mp hm)
    exact ((flt_faithful_module A B).out 1 2).mpr h5
  tfae_finish

/-- **Corollary (flat local homomorphisms).** A flat local homomorphism `A → B` of local rings is
faithfully flat, so `Spec B → Spec A` is surjective. -/
@[book "cor:flt-local-faithful"]
theorem flt_local_faithful {A : Type u} {B : Type v} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (φ : A →+* B) [IsLocalHom φ] (hφ : FltFlatHom φ) :
    FltFaithfullyFlatHom φ ∧ Function.Surjective (PrimeSpectrum.comap φ) := by
  have h1 : FltFaithfullyFlatHom φ := by
    refine ((flt_faithful φ hφ).out 1 2).mpr fun m _ => ?_
    rw [IsLocalRing.eq_maximalIdeal ‹m.IsMaximal›]
    have h2 := ((IsLocalRing.local_hom_tfae φ).out 1 3).mp ‹IsLocalHom φ›
    exact ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal B).ne_top h2
  exact ⟨h1, ((flt_faithful φ hφ).out 1 3).mp h1⟩

/-! ### Section 12.6: going down and dimension -/

/-- **Theorem (flat maps have going down).** Every flat ring map `φ : A → B` has going down. More
generally, let `p₀ ⊆ p₁ ⊆ … ⊆ pₙ` be primes of `A` and `qₙ` a prime of `B` over `pₙ`. Then there are
primes `q₀ ⊆ q₁ ⊆ … ⊆ qₙ` of `B` with `qᵢ` over `pᵢ` for all `i`.

In Lean: going down is written out in the first part: for primes `p' ⊆ p` of `A` and a prime `q`
of `B` over `p` there is a prime `q' ⊆ q` of `B` over `p'`. -/
@[book "thm:flt-going-down"]
theorem flt_going_down {A : Type u} {B : Type v} [CommRing A] [CommRing B] (φ : A →+* B)
    (hφ : FltFlatHom φ) :
    (∀ (p' p : PrimeSpectrum A) (q : PrimeSpectrum B), p' ≤ p → PrimeSpectrum.comap φ q = p →
      ∃ q' ≤ q, PrimeSpectrum.comap φ q' = p') ∧
    ∀ (n : ℕ) (p : Fin (n + 1) → PrimeSpectrum A), Monotone p → ∀ q : PrimeSpectrum B,
      PrimeSpectrum.comap φ q = p (Fin.last n) →
      ∃ Q : Fin (n + 1) → PrimeSpectrum B, Monotone Q ∧ Q (Fin.last n) = q ∧
        ∀ i, PrimeSpectrum.comap φ (Q i) = p i := by
  have key : ∀ (p' p : PrimeSpectrum A) (q : PrimeSpectrum B), p' ≤ p →
      PrimeSpectrum.comap φ q = p → ∃ q' ≤ q, PrimeSpectrum.comap φ q' = p' := by
    intro p' p q hp hq
    let _ := φ.toAlgebra
    have _ : Module.Flat A B := hφ
    have _ : q.asIdeal.LiesOver p.asIdeal := ⟨(congrArg PrimeSpectrum.asIdeal hq).symm⟩
    obtain ⟨Q, h1, h2, h3⟩ := Ideal.exists_ideal_le_liesOver_of_le (R := A) (p := p'.asIdeal)
      (q := p.asIdeal) q.asIdeal hp
    exact ⟨⟨Q, h2⟩, h1, PrimeSpectrum.ext h3.over.symm⟩
  refine ⟨key, fun n => ?_⟩
  induction n with
  | zero =>
    intro p _ q hq
    refine ⟨fun _ => q, monotone_const, rfl, fun i => ?_⟩
    rw [hq]
    exact congrArg p (Fin.ext (by have := i.2; simp only [Fin.val_last]; omega))
  | succ n ih =>
    intro p hp q hq
    obtain ⟨q', h1, h2⟩ := key (p (Fin.last n).castSucc) _ q (hp (Fin.le_last _)) hq
    obtain ⟨Q, h3, h4, h5⟩ := ih (fun i => p i.castSucc)
      (fun i j hij => hp (Fin.castSucc_le_castSucc_iff.mpr hij)) q' h2
    refine ⟨Fin.snoc Q q, ?_, by simp, fun i => ?_⟩
    · have h6 : ∀ i, Q i ≤ q := fun i => (h3 (Fin.le_last i)).trans (h4.le.trans h1)
      intro i j
      refine Fin.lastCases (fun _ => ?_) (fun j => ?_) j
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · simp
        · simpa using h6 i
      · refine Fin.lastCases (fun h => ?_) (fun i h => ?_) i
        · exact absurd h (not_le_of_gt (Fin.castSucc_lt_last j))
        · simpa using h3 (Fin.castSucc_le_castSucc_iff.mp h)
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hq
      · simpa using h5 i

/-- **Proposition (dimension of a flat local homomorphism).** Let `(A, m) → (B, n)` be a local
homomorphism of Noetherian local rings. If it has going down, in particular if it is flat, then
`dim B = dim A + dim B / mB`.

In Lean: `B` is an `A`-algebra, and going down is Mathlib's `Algebra.HasGoingDown`. A flat algebra
has it, and the second part states this case. -/
@[book "prop:flt-dimension-formula"]
theorem flt_dimension_formula (A : Type u) (B : Type v) [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] :
    (Algebra.HasGoingDown A B → prspDim B =
      prspDim A + prspDim (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B))) ∧
    (Module.Flat A B → prspDim B =
      prspDim A + prspDim (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B))) := by
  have key : Algebra.HasGoingDown A B → prspDim B =
      prspDim A + prspDim (B ⧸ (IsLocalRing.maximalIdeal A).map (algebraMap A B)) := by
    intro _
    let I := (IsLocalRing.maximalIdeal A).map (algebraMap A B)
    have h0 : IsLocalHom (algebraMap A B) ↔ I ≤ IsLocalRing.maximalIdeal B :=
      (IsLocalRing.local_hom_tfae (algebraMap A B)).out 1 3
    have hI : I ≤ IsLocalRing.maximalIdeal B := h0.mp inferInstance
    have h1 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
      (IsLocalRing.maximalIdeal A) (IsLocalRing.maximalIdeal B)
    have _ : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal B).ne_top hI)
    have _ : IsLocalRing (B ⧸ I) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have h2 : (IsLocalRing.maximalIdeal B).map (Ideal.Quotient.mk I) =
        IsLocalRing.maximalIdeal (B ⧸ I) :=
      IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
    change ringKrullDim B = ringKrullDim A + ringKrullDim (B ⧸ I)
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← h2, h1]
    rfl
  exact ⟨key, fun _ => key inferInstance⟩

/-! ### Section 12.7: completion is flat -/

/-- **Proposition (completion is flat).** Let `A` be a Noetherian ring, `I` an ideal and `Â` the
`I`-adic completion of `A`.

1. `Â` is flat over `A`.
2. `Â` is faithfully flat over `A` exactly when `I` lies in the Jacobson radical of `A`, that is, in
   every maximal ideal. -/
@[book "prop:flt-completion"]
theorem flt_completion (A : Type u) [CommRing A] [IsNoetherianRing A] (I : Ideal A) :
    Module.Flat A (AcmpCompletion I A) ∧
    (FltFaithfullyFlat A (AcmpCompletion I A) ↔ I ≤ Ring.jacobson A) ∧
    (I ≤ Ring.jacobson A ↔ ∀ m : Ideal A, m.IsMaximal → I ≤ m) := by
  have h0 : I ≤ Ring.jacobson A ↔ ∀ m : Ideal A, m.IsMaximal → I ≤ m := by
    rw [Ring.jacobson_eq_sInf_isMaximal, le_sInf_iff]
    rfl
  have h1 : Module.Flat A (AdicCompletion I A) := inferInstance
  refine ⟨h1, ?_, h0⟩
  rw [h0]
  refine ((flt_faithful_module A (AdicCompletion I A)).out 1 2).trans ?_
  refine forall₂_congr fun m hm => ?_
  rw [Ideal.smul_top_eq_map, Ne, Submodule.restrictScalars_eq_top_iff]
  constructor
  · intro h
    by_contra hIm
    apply h
    obtain ⟨i, hi, c, hc, hic⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp
      (hm.1.2 _ (lt_of_le_of_ne le_sup_right fun h2 => hIm (h2 ▸ le_sup_left)) : I ⊔ m = ⊤))
    have hcomp : IsAdicComplete (I.map (algebraMap A (AdicCompletion I A)))
        (AdicCompletion I A) := (acmp_complete I (IsNoetherian.noetherian I) A).2.2.2
    have h3 := @IsAdicComplete.le_jacobson _ _ _ hcomp _ (Ideal.mem_map_of_mem _ hi)
    have h4 := Ring.mem_jacobson_iff.mp h3 (-1)
    refine Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem (algebraMap A _) hc) ?_
    have h5 : algebraMap A (AdicCompletion I A) c =
        algebraMap A (AdicCompletion I A) i * -1 + 1 := by
      have h6 := congrArg (algebraMap A (AdicCompletion I A)) hic
      rw [map_add, map_one] at h6
      linear_combination h6
    rw [h5]
    exact h4
  · intro hIm h
    have h2 : (m.map (algebraMap A (AdicCompletion I A))).map
        ((Ideal.Quotient.factor hIm).comp (AdicCompletion.evalOneₐ I).toRingHom) = ⊥ := by
      rw [Ideal.map_map, eq_bot_iff, Ideal.map_le_iff_le_comap]
      intro a ha
      change Ideal.Quotient.factor hIm (AdicCompletion.evalOneₐ I (algebraMap A _ a)) = 0
      rw [AlgHom.commutes]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    rw [h, Ideal.map_top] at h2
    have _ : Nontrivial (A ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr hm.ne_top
    exact top_ne_bot h2

/-! ### Section 12.8: flat families -/

/-- **Proposition (flatness over a principal ideal domain).** Let `A` be a principal ideal domain
and `M` an `A`-module.

1. `M` is flat exactly when it has no torsion elements except `0`. It is enough to check that
   multiplication by `π` is injective on `M` for every irreducible `π` in `A`.
2. If `M` is finitely generated, then `M` is flat exactly when it is free.

In Lean: the second sentence of part 1 is stated as a second condition that is equivalent to
flatness. -/
@[book "prop:flt-pid"]
theorem flt_pid (A : Type u) (M : Type v) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
    [AddCommGroup M] [Module A M] :
    (Module.Flat A M ↔ ∀ x : M, (∃ a : A, a ≠ 0 ∧ a • x = 0) → x = 0) ∧
    (Module.Flat A M ↔ ∀ π : A, Irreducible π → Function.Injective fun x : M => π • x) ∧
    (Module.Finite A M → (Module.Flat A M ↔ Module.Free A M)) := by
  have h1 := flt_dedekind A M
  refine ⟨h1, ?_, fun _ => ⟨fun _ => inferInstance, fun _ => inferInstance⟩⟩
  rw [h1]
  constructor
  · intro h π hπ x y hxy
    refine sub_eq_zero.mp (h _ ⟨π, hπ.ne_zero, ?_⟩)
    rw [smul_sub, sub_eq_zero]
    exact hxy
  · rintro h x ⟨a, ha, hax⟩
    revert x
    induction a using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact absurd rfl ha
    | h₂ a hu => exact fun x hx => (hu.smul_eq_zero).mp hx
    | h₃ a π ha0 hπ ih =>
      intro x hx
      refine ih ha0 x (h π hπ.irreducible ?_)
      change π • a • x = π • 0
      rw [smul_smul, smul_zero, hx]

section FibreRank

variable {A : Type u} [CommRing A]

/-- The dimension of the fibre `k(p) ⊗ M` of a module `M` over the residue field `k(p)`. -/
noncomputable def fltFibreRank (M : Type v) [AddCommGroup M] [Module A M]
    (p : PrimeSpectrum A) : ℕ :=
  Module.finrank p.asIdeal.ResidueField (TensorProduct A p.asIdeal.ResidueField M)

/-- The dimension of `K ⊗ M` is the same for all fields `K` that contain the domain `A`. -/
private theorem flt_generic_rank [IsDomain A] (M : Type v) [AddCommGroup M] [Module A M]
    (K : Type w) [Field K] [Algebra A K] (h : Function.Injective (algebraMap A K)) :
    Module.finrank K (TensorProduct A K M) =
      Module.finrank (FractionRing A) (TensorProduct A (FractionRing A) M) := by
  let : Algebra (FractionRing A) K := (IsFractionRing.lift h).toAlgebra
  have : IsScalarTower A (FractionRing A) K :=
    .of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap h x).symm
  rw [← (TensorProduct.AlgebraTensorModule.cancelBaseChange A (FractionRing A) K K M).finrank_eq,
    Module.finrank_baseChange]

/-- The two ranks of `M` that belong to a prime `p` of a domain, read off from `M_p`. -/
private theorem flt_rank_local [IsDomain A] (M : Type v) [AddCommGroup M] [Module A M]
    (p : PrimeSpectrum A) :
    fltFibreRank M p = Module.finrank
        (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal))
        (TensorProduct (Localization.AtPrime p.asIdeal)
          (IsLocalRing.ResidueField (Localization.AtPrime p.asIdeal))
          (TensorProduct A (Localization.AtPrime p.asIdeal) M)) ∧
      fltFibreRank M (⊥ : PrimeSpectrum A) =
        Module.finrank (FractionRing (Localization.AtPrime p.asIdeal))
        (TensorProduct (Localization.AtPrime p.asIdeal)
          (FractionRing (Localization.AtPrime p.asIdeal))
          (TensorProduct A (Localization.AtPrime p.asIdeal) M)) := by
  constructor
  · exact (TensorProduct.AlgebraTensorModule.cancelBaseChange A (Localization.AtPrime p.asIdeal)
      p.asIdeal.ResidueField p.asIdeal.ResidueField M).finrank_eq.symm
  · rw [(TensorProduct.AlgebraTensorModule.cancelBaseChange A (Localization.AtPrime p.asIdeal)
      (FractionRing (Localization.AtPrime p.asIdeal))
      (FractionRing (Localization.AtPrime p.asIdeal)) M).finrank_eq, fltFibreRank,
      flt_generic_rank, flt_generic_rank M (FractionRing (Localization.AtPrime p.asIdeal))]
    · rw [IsScalarTower.algebraMap_eq A (Localization.AtPrime p.asIdeal)]
      exact (IsFractionRing.injective (Localization.AtPrime p.asIdeal)
        (FractionRing (Localization.AtPrime p.asIdeal))).comp
        (IsLocalization.injective (Localization.AtPrime p.asIdeal)
          p.asIdeal.primeCompl_le_nonZeroDivisors)
    · rw [injective_iff_map_eq_zero]
      intro x hx
      exact Ideal.algebraMap_residueField_eq_zero.mp hx

/-- A finitely generated module over a local domain is free if its fibre at the maximal ideal and
its generic fibre have the same dimension. -/
private theorem flt_free_of_rank {R : Type u} {N : Type v} [CommRing R] [IsDomain R]
    [IsLocalRing R] [AddCommGroup N] [Module R N] [Module.Finite R N]
    (h : Module.finrank (IsLocalRing.ResidueField R)
        (TensorProduct R (IsLocalRing.ResidueField R) N) =
      Module.finrank (FractionRing R) (TensorProduct R (FractionRing R) N)) :
    Module.Free R N := by
  let b := Module.finBasis (IsLocalRing.ResidueField R)
    (TensorProduct R (IsLocalRing.ResidueField R) N)
  have h1 : ∀ i, ∃ n : N, (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] n = b i := fun i =>
    TensorProduct.mk_surjective R N (IsLocalRing.ResidueField R) IsLocalRing.residue_surjective _
  choose f hf using h1
  have h2 := IsLocalRing.span_eq_top_of_tmul_eq_basis f b hf
  have h3 : LinearIndependent (FractionRing R)
      (fun i => (1 : FractionRing R) ⊗ₜ[R] f i) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ (by simp [h])
    have h4 := Submodule.baseChange_span (R := R) (A := FractionRing R) (Set.range f)
    rw [h2, Submodule.baseChange_top] at h4
    rw [h4, ← Set.range_comp]
    exact le_rfl
  refine Module.Free.of_basis (Module.Basis.mk (v := f) ?_ h2.ge)
  rw [Fintype.linearIndependent_iff] at h3 ⊢
  intro g hg i
  refine IsFractionRing.injective R (FractionRing R) ?_
  rw [map_zero]
  refine h3 (fun i => algebraMap R (FractionRing R) (g i)) ?_ i
  have h5 := congrArg (fun n : N => (1 : FractionRing R) ⊗ₜ[R] n) hg
  simp only [TensorProduct.tmul_sum, TensorProduct.tmul_zero] at h5
  rw [← h5]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
    TensorProduct.smul_tmul]

/-- The fibre at `p` and the generic fibre of a finitely generated module have the same dimension
if and only if `M_p` is free. -/
private theorem flt_rank_iff_free [IsDomain A] (M : Type v) [AddCommGroup M] [Module A M]
    [Module.Finite A M] (p : PrimeSpectrum A) :
    fltFibreRank M p = fltFibreRank M (⊥ : PrimeSpectrum A) ↔
      Module.Free (Localization.AtPrime p.asIdeal)
        (TensorProduct A (Localization.AtPrime p.asIdeal) M) := by
  obtain ⟨h1, h2⟩ := flt_rank_local M p
  rw [h1, h2]
  refine ⟨flt_free_of_rank, fun h => ?_⟩
  exact Module.finrank_baseChange.trans Module.finrank_baseChange.symm

private theorem flt_flat_local [IsDomain A] (M : Type v) [AddCommGroup M] [Module A M]
    [Module.Finite A M] (p : PrimeSpectrum A)
    (h : fltFibreRank M p = fltFibreRank M (⊥ : PrimeSpectrum A)) :
    Module.Flat A (LocalizedModule p.asIdeal.primeCompl M) := by
  have h1 := (flt_rank_iff_free M p).mp h
  have h2 : Module.Flat (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl M) :=
    .of_linearEquiv (LocalizedModule.equivTensorProduct p.asIdeal.primeCompl M)
  have h3 : Module.Flat A (Localization.AtPrime p.asIdeal) :=
    IsLocalization.flat _ p.asIdeal.primeCompl
  exact Module.Flat.trans A (Localization.AtPrime p.asIdeal) _

/-- A finitely generated module over a domain is flat if all its fibres have the same dimension. -/
private theorem flt_flat_of_rank [IsDomain A] (M : Type v) [AddCommGroup M] [Module A M]
    [Module.Finite A M]
    (h : ∀ p : PrimeSpectrum A, fltFibreRank M p = fltFibreRank M (⊥ : PrimeSpectrum A)) :
    Module.Flat A M :=
  Module.flat_of_localized_maximal _ fun P hP => flt_flat_local M ⟨P, hP.isPrime⟩ (h _)

private theorem flt_rank_of_flat [IsDomain A] (M : Type v) [AddCommGroup M] [Module A M]
    [Module.Finite A M] [Module.Flat A M] (p : PrimeSpectrum A) :
    fltFibreRank M p = fltFibreRank M (⊥ : PrimeSpectrum A) :=
  (flt_rank_iff_free M p).mpr Module.free_of_flat_of_isLocalRing

private theorem flt_smul_mono (p : Ideal A) {M : Type v} [AddCommGroup M] [Module A M]
    {N N' : Submodule A M} (h : N ≤ N') {x : M} (hx : x ∈ p • N) : x ∈ p • N' :=
  have h1 : p • N ≤ p • N' := smul_mono_right p h
  h1 hx

/-- Base change in two steps keeps the injectivity of `C ⊗ i`. -/
private theorem flt_tower_injective {B : Type u} {C : Type u} [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] {L F : Type v}
    [AddCommGroup L] [AddCommGroup F] [Module A L] [Module A F] (i : L →ₗ[A] F) :
    Function.Injective ((i.baseChange B).lTensor C) ↔ Function.Injective (i.lTensor C) := by
  have h : ∀ x, TensorProduct.AlgebraTensorModule.cancelBaseChange A B B C F
      ((i.baseChange B).lTensor C x) =
        i.lTensor C (TensorProduct.AlgebraTensorModule.cancelBaseChange A B B C L x) := by
    intro x
    induction x with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c y =>
      induction y with
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul b l => simp
  constructor
  · intro h1 x y hxy
    refine (TensorProduct.AlgebraTensorModule.cancelBaseChange A B B C L).symm.injective (h1 ?_)
    refine (TensorProduct.AlgebraTensorModule.cancelBaseChange A B B C F).injective ?_
    rw [h, h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hxy]
  · intro h1 x y hxy
    refine (TensorProduct.AlgebraTensorModule.cancelBaseChange A B B C L).injective (h1 ?_)
    rw [← h, ← h, hxy]

/-- Let `N = F / L` with `F` flat and finitely generated. If `L ∩ pF = pL`, then the fibre of `N` at
`p` and the generic fibre have the same dimension. -/
private theorem flt_rank_of_relations [IsDomain A] [IsNoetherianRing A] {F N : Type v}
    [AddCommGroup F] [Module A F] [Module.Finite A F] [Module.Flat A F] [AddCommGroup N]
    [Module A N] (g : F →ₗ[A] N) (hg : Function.Surjective g) (p : PrimeSpectrum A)
    (h : ∀ l : LinearMap.ker g, (l : F) ∈ p.asIdeal • (⊤ : Submodule A F) →
      l ∈ p.asIdeal • (⊤ : Submodule A (LinearMap.ker g))) :
    fltFibreRank N p = fltFibreRank N (⊥ : PrimeSpectrum A) := by
  have hN : Module.Finite A N := .of_surjective g hg
  rw [flt_rank_iff_free]
  have h1 : Function.Injective ((LinearMap.ker g).subtype.baseChange (A ⧸ p.asIdeal)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨l, rfl⟩ := TensorProduct.mk_surjective A (LinearMap.ker g) (A ⧸ p.asIdeal)
      Ideal.Quotient.mk_surjective x
    rw [TensorProduct.mk_apply, LinearMap.baseChange_tmul, Submodule.subtype_apply,
      ← map_one (Ideal.Quotient.mk p.asIdeal)] at hx
    have h2 := congrArg (TensorProduct.quotTensorEquivQuotSMul F p.asIdeal) hx
    rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul, map_zero,
      Submodule.Quotient.mk_eq_zero] at h2
    refine (TensorProduct.quotTensorEquivQuotSMul _ p.asIdeal).injective ?_
    rw [TensorProduct.mk_apply, ← map_one (Ideal.Quotient.mk p.asIdeal),
      TensorProduct.quotTensorEquivQuotSMul_mk_tmul, one_smul, map_zero,
      Submodule.Quotient.mk_eq_zero]
    exact h l h2
  have h2 : Module.Flat (A ⧸ p.asIdeal) p.asIdeal.ResidueField :=
    IsLocalization.flat _ (nonZeroDivisors (A ⧸ p.asIdeal))
  have h3 : Function.Injective ((LinearMap.ker g).subtype.lTensor p.asIdeal.ResidueField) :=
    (flt_tower_injective (B := A ⧸ p.asIdeal) _).mp
      (Module.Flat.lTensor_preserves_injective_linearMap _ h1)
  have h4 := (flt_tower_injective (B := Localization.AtPrime p.asIdeal)
    (C := p.asIdeal.ResidueField) (LinearMap.ker g).subtype).mpr h3
  have h5 : Module.Free (Localization.AtPrime p.asIdeal)
      (TensorProduct A (Localization.AtPrime p.asIdeal) F) := Module.free_of_flat_of_isLocalRing
  exact Module.free_of_lTensor_residueField_injective
    ((LinearMap.ker g).subtype.baseChange (Localization.AtPrime p.asIdeal))
    (g.baseChange (Localization.AtPrime p.asIdeal)) (LinearMap.lTensor_surjective _ hg)
    (lTensor_exact _ g.exact_subtype_ker_map hg) h4

/-- If `M_p` is flat, then a relation in `M` becomes trivial after a multiplication by some
`s ∉ p`. -/
private theorem flt_kill (M : Type v) [AddCommGroup M] [Module A M] (p : Ideal A) [p.IsPrime]
    (h : Module.Flat A (LocalizedModule p.primeCompl M)) (I : Ideal A)
    (w : TensorProduct A M I) (hw : I.subtype.lTensor M w = 0) : ∃ s : A, s ∉ p ∧ s • w = 0 := by
  let g := LocalizedModule.mkLinearMap p.primeCompl M
  have h1 : TensorProduct.AlgebraTensorModule.rTensor A I g w = 0 := by
    refine Module.Flat.lTensor_preserves_injective_linearMap I.subtype I.subtype_injective ?_
    rw [map_zero]
    have h2 : I.subtype.lTensor (LocalizedModule p.primeCompl M) (g.rTensor I w) =
        g.rTensor A (I.subtype.lTensor M w) := by
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
        LinearMap.rTensor_comp_lTensor]
    rw [hw, map_zero] at h2
    exact h2
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff p.primeCompl
    (TensorProduct.AlgebraTensorModule.rTensor A I g)).mp h1
  exact ⟨s, s.2, hs⟩

end FibreRank

section Families

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A : Type u} [CommRing A] {m : ℕ} (J : Ideal (MvPolynomial (Fin (m + 1)) A))

/-- The part `S_n` of degree `n` of `S = A[x₀, …, xₘ] / J`, the set of the classes of the
homogeneous polynomials of degree `n`. -/
noncomputable def fltPiece (n : ℕ) : Submodule A (MvPolynomial (Fin (m + 1)) A ⧸ J) :=
  (homogeneousSubmodule (Fin (m + 1)) A n).map (Ideal.Quotient.mkₐ A J).toLinearMap

private theorem flt_piece_mem {n : ℕ} {f : MvPolynomial (Fin (m + 1)) A}
    (hf : f ∈ homogeneousSubmodule (Fin (m + 1)) A n) : Ideal.Quotient.mk J f ∈ fltPiece J n :=
  ⟨f, hf, rfl⟩

private theorem flt_piece_finite (n : ℕ) : Module.Finite A (fltPiece J n) :=
  .of_fg ((homogeneousSubmodule_fg (Fin (m + 1)) A n).map _)

variable {J}

/-- The projection of `S` to its part of degree `n`. -/
private noncomputable def fltProj (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) A))
    (n : ℕ) : (MvPolynomial (Fin (m + 1)) A ⧸ J) →ₗ[A] fltPiece J n :=
  ((J.restrictScalars A).liftQ
    (((Ideal.Quotient.mkₐ A J).toLinearMap.comp (homogeneousComponent n)).codRestrict
      (fltPiece J n) fun f => flt_piece_mem J (homogeneousComponent_mem n f)) (by
      intro f hf
      refine Subtype.ext ?_
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (homogeneousComponent_mem_of_mem hJ hf n))).comp
    (Submodule.Quotient.restrictScalarsEquiv A J).symm.toLinearMap

private theorem flt_proj_mk (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) A)) (n : ℕ)
    (f : MvPolynomial (Fin (m + 1)) A) :
    (fltProj hJ n (Ideal.Quotient.mk J f) : MvPolynomial (Fin (m + 1)) A ⧸ J) =
      Ideal.Quotient.mk J (homogeneousComponent n f) :=
  rfl

private theorem flt_proj_piece (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) A))
    (n k : ℕ) (s : fltPiece J k) :
    (fltProj hJ n s : MvPolynomial (Fin (m + 1)) A ⧸ J) = if n = k then (s : _ ⧸ J) else 0 := by
  obtain ⟨s, f, hf, rfl⟩ := s
  change (fltProj hJ n (Ideal.Quotient.mk J f) : MvPolynomial (Fin (m + 1)) A ⧸ J) =
    if n = k then Ideal.Quotient.mk J f else 0
  rw [flt_proj_mk, homogeneousComponent_of_mem hf]
  split_ifs
  · rfl
  · exact map_zero _

private theorem flt_piece_flat (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) A))
    [Module.Flat A (MvPolynomial (Fin (m + 1)) A ⧸ J)] (n : ℕ) : Module.Flat A (fltPiece J n) :=
  .of_retract (fltPiece J n).subtype (fltProj hJ n) <| LinearMap.ext fun s => Subtype.ext <| by
    rw [LinearMap.comp_apply, Submodule.subtype_apply, flt_proj_piece, ite_eq_left rfl,
      LinearMap.id_apply]

private theorem flt_flat_of_pieces
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) A))
    (h : ∀ n, Module.Flat A (fltPiece J n)) :
    Module.Flat A (MvPolynomial (Fin (m + 1)) A ⧸ J) := by
  have h1 : ∀ n, (fltProj hJ n).comp (DirectSum.coeLinearMap (fltPiece J)) =
      DirectSum.component A ℕ (fun n => fltPiece J n) n := by
    intro n
    refine DirectSum.linearMap_ext _ fun k => LinearMap.ext fun s => Subtype.ext ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, DirectSum.coeLinearMap_lof, flt_proj_piece,
      LinearMap.comp_apply, DirectSum.component.of]
    by_cases hnk : k = n
    · subst hnk
      simp
    · rw [ite_eq_right (Ne.symm hnk), dite_eq_right hnk]
      rfl
  refine .of_linearEquiv (LinearEquiv.ofBijective (DirectSum.coeLinearMap (fltPiece J))
    ⟨?_, ?_⟩).symm
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine DirectSum.ext_component A fun n => ?_
    rw [← h1, LinearMap.comp_apply, hx, map_zero, map_zero]
  · intro s
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective s
    refine ⟨∑ n ∈ Finset.range (f.totalDegree + 1), DirectSum.lof A ℕ (fun n => fltPiece J n) n
      ⟨_, flt_piece_mem J (homogeneousComponent_mem n f)⟩, ?_⟩
    rw [map_sum]
    simp only [DirectSum.coeLinearMap_lof]
    rw [← map_sum, sum_homogeneousComponent]

/-- **Proposition (flat graded rings have constant Hilbert functions).** Let `A` be a
Noetherian domain and `S = A[x₀, …, xₘ] / J`, where `J` is a homogeneous ideal and each `xᵢ` has
degree `1`. For a prime `p` of `A` let `S(p) = S ⊗ k(p)`.

1. If `S` is flat over `A`, then for each `n` the number `dim S(p)_n` over `k(p)` is the same for
   all primes `p`.
2. If `A` is a principal ideal domain and for each `n` these numbers are the same for all primes
   `p`, then `S` is flat over `A`.

In Lean: `S_n` is `fltPiece J n`. It is a direct summand of `S`, so the part of degree `n` of
`k(p) ⊗ S` is `k(p) ⊗ S_n`, and `fltFibreRank` is the dimension of this space over `k(p)`. -/
@[book "prop:flt-hilbert"]
theorem flt_hilbert [IsDomain A] [IsNoetherianRing A]
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) A)) :
    (Module.Flat A (MvPolynomial (Fin (m + 1)) A ⧸ J) → ∀ (n : ℕ) (p q : PrimeSpectrum A),
      fltFibreRank (fltPiece J n) p = fltFibreRank (fltPiece J n) q) ∧
    (IsPrincipalIdealRing A → (∀ (n : ℕ) (p q : PrimeSpectrum A),
        fltFibreRank (fltPiece J n) p = fltFibreRank (fltPiece J n) q) →
      Module.Flat A (MvPolynomial (Fin (m + 1)) A ⧸ J)) := by
  have hfin := flt_piece_finite J
  refine ⟨fun _ n p q => ?_, fun _ h => flt_flat_of_pieces hJ fun n =>
    flt_flat_of_rank _ fun p => h n p (⊥ : PrimeSpectrum A)⟩
  have := flt_piece_flat hJ n
  rw [flt_rank_of_flat, flt_rank_of_flat _ q]

/-! The charts of the projective family -/

variable (J)

/-- The elements of degree `0` of the localization `S_{xᵢ}` of `S = A[x₀, …, xₘ] / J`, as a module
over `A`. They are the elements `y` with `xᵢⁿ y = s` for some `n` and some `s ∈ S_n`. -/
noncomputable def fltChart (i : Fin (m + 1)) :
    Submodule A (Localization.Away (Ideal.Quotient.mk J (X i))) where
  carrier := {y | ∃ n, ∃ s ∈ fltPiece J n,
    algebraMap _ _ (Ideal.Quotient.mk J (X i)) ^ n * y = algebraMap _ _ s}
  zero_mem' := ⟨0, 0, zero_mem _, by rw [mul_zero, map_zero]⟩
  add_mem' := by
    rintro y z ⟨n, _, ⟨f, hf, rfl⟩, hy⟩ ⟨k, _, ⟨g, hg, rfl⟩, hz⟩
    refine ⟨n + k, _, flt_piece_mem J (f := X i ^ k * f + X i ^ n * g) (add_mem ?_ ?_), ?_⟩
    · have h := ((isHomogeneous_X A i).pow k).mul hf
      rwa [one_mul, add_comm k n] at h
    · have h := ((isHomogeneous_X A i).pow n).mul hg
      rwa [one_mul] at h
    · rw [map_add, map_mul, map_mul, map_add, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
      change _ = _ ^ k * algebraMap _ _ ((Ideal.Quotient.mkₐ A J).toLinearMap f) +
        _ ^ n * algebraMap _ _ ((Ideal.Quotient.mkₐ A J).toLinearMap g)
      rw [← hy, ← hz]
      ring
  smul_mem' := by
    rintro a y ⟨n, s, hs, hy⟩
    refine ⟨n, a • s, Submodule.smul_mem _ a hs, ?_⟩
    rw [mul_smul_comm, hy]
    exact (map_smul (IsScalarTower.toAlgHom A (MvPolynomial (Fin (m + 1)) A ⧸ J)
      (Localization.Away (Ideal.Quotient.mk J (X i)))) a s).symm

variable (i : Fin (m + 1))

private theorem flt_unit (n : ℕ) (y : Localization.Away (Ideal.Quotient.mk J (X i))) :
    algebraMap _ _ (Ideal.Quotient.mk J (X i)) ^ n *
      (IsLocalization.Away.invSelf (Ideal.Quotient.mk J (X i)) ^ n * y) = y := by
  rw [← mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, one_mul]

/-- The map from `S_n` to the elements of degree `0` of `S_{xᵢ}`, with `s ↦ s / xᵢⁿ`. -/
private noncomputable def fltToChart (n : ℕ) : fltPiece J n →ₗ[A] fltChart J i :=
  ((LinearMap.mulLeft A
      ((IsLocalization.Away.invSelf (Ideal.Quotient.mk J (X i)) :
        Localization.Away (Ideal.Quotient.mk J (X i))) ^ n)).comp
    ((IsScalarTower.toAlgHom A (MvPolynomial (Fin (m + 1)) A ⧸ J)
      (Localization.Away (Ideal.Quotient.mk J (X i)))).toLinearMap.comp
      (fltPiece J n).subtype)).codRestrict _ fun s => ⟨n, s, s.2, flt_unit J i n _⟩

private theorem flt_toChart_mul (n : ℕ) (s : fltPiece J n) :
    algebraMap _ _ (Ideal.Quotient.mk J (X i)) ^ n *
      (fltToChart J i n s : Localization.Away (Ideal.Quotient.mk J (X i))) =
        algebraMap _ _ (s : MvPolynomial (Fin (m + 1)) A ⧸ J) :=
  flt_unit J i n _

private theorem flt_chart_ext (n : ℕ) {y z : fltChart J i}
    (h : algebraMap _ _ (Ideal.Quotient.mk J (X i)) ^ n *
        (y : Localization.Away (Ideal.Quotient.mk J (X i))) =
      algebraMap _ _ (Ideal.Quotient.mk J (X i)) ^ n * z) : y = z := by
  refine Subtype.ext ?_
  rw [← flt_unit J i n (y : Localization.Away (Ideal.Quotient.mk J (X i))),
    ← flt_unit J i n (z : Localization.Away (Ideal.Quotient.mk J (X i))), mul_left_comm, h,
    mul_left_comm]

private theorem flt_toChart_surj (y : fltChart J i) :
    ∃ (n : ℕ) (s : fltPiece J n), fltToChart J i n s = y := by
  obtain ⟨y, n, s, hs, h⟩ := y
  exact ⟨n, ⟨s, hs⟩, flt_chart_ext J i n ((flt_toChart_mul J i n _).trans h.symm)⟩

/-- The multiplication by `xᵢᵏ` from `S_n` to `S_{n+k}`. -/
private noncomputable def fltShift (n k : ℕ) : fltPiece J n →ₗ[A] fltPiece J (n + k) :=
  ((LinearMap.mulLeft A (Ideal.Quotient.mk J (X i) ^ k)).comp
    (fltPiece J n).subtype).codRestrict _ (by
      rintro ⟨_, f, hf, rfl⟩
      have h := ((isHomogeneous_X A i).pow k).mul hf
      rw [one_mul, add_comm k n] at h
      have h1 := flt_piece_mem J h
      rwa [map_mul, map_pow] at h1)

private theorem flt_toChart_shift (n k : ℕ) :
    (fltToChart J i (n + k)).comp (fltShift J i n k) = fltToChart J i n := by
  refine LinearMap.ext fun s => flt_chart_ext J i (n + k) ?_
  rw [LinearMap.comp_apply, flt_toChart_mul]
  change algebraMap _ _ (Ideal.Quotient.mk J (X i) ^ k * (s : _ ⧸ J)) = _
  rw [map_mul, map_pow, ← flt_toChart_mul J i n s]
  ring

private theorem flt_toChart_zero (n : ℕ) (s : fltPiece J n) (h : fltToChart J i n s = 0) :
    ∃ k, fltShift J i n k s = 0 := by
  have h1 := flt_toChart_mul J i n s
  rw [h, ZeroMemClass.coe_zero, mul_zero] at h1
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers (Ideal.Quotient.mk J (X i))) _ _).mp h1.symm
  exact ⟨k, Subtype.ext hk⟩

private theorem flt_chart_range (I : Ideal A) (z : TensorProduct A (fltChart J i) I) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ w, (fltToChart J i n).rTensor I w = z := by
  induction z with
  | tmul y a =>
    obtain ⟨n, s, rfl⟩ := flt_toChart_surj J i y
    refine ⟨n, fun k hk => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
    refine ⟨fltShift J i n k s ⊗ₜ a, ?_⟩
    rw [LinearMap.rTensor_tmul, ← LinearMap.comp_apply, flt_toChart_shift]
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨max a b, fun n hn => ?_⟩
    obtain ⟨v, rfl⟩ := ha n (le_of_max_le_left hn)
    obtain ⟨w, rfl⟩ := hb n (le_of_max_le_right hn)
    exact ⟨v + w, map_add _ _ _⟩

private theorem flt_rid_natural {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module A M]
    [Module A N] (f : M →ₗ[A] N) (t : TensorProduct A M A) :
    TensorProduct.rid A N (f.rTensor A t) = f (TensorProduct.rid A M t) := by
  induction t with
  | tmul x a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem flt_square {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module A M]
    [Module A N] (f : M →ₗ[A] N) (I : Ideal A) (w : TensorProduct A M I) :
    I.subtype.lTensor N (f.rTensor I w) = f.rTensor A (I.subtype.lTensor M w) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

/-- If for each prime `p` the fibres of `S_n` at `p` and at `0` have the same dimension for all
large `n`, then the elements of degree `0` of `S_{xᵢ}` form a flat module. -/
private theorem flt_chart_flat [IsDomain A]
    (h : ∀ p : PrimeSpectrum A, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      fltFibreRank (fltPiece J n) p = fltFibreRank (fltPiece J n) (⊥ : PrimeSpectrum A)) :
    Module.Flat A (fltChart J i) := by
  have hfin := flt_piece_finite J
  rw [Module.Flat.iff_lTensor_injective']
  intro I
  rw [injective_iff_map_eq_zero]
  intro z hz
  have key : ∀ p : Ideal A, p.IsPrime → ∃ s : A, s ∉ p ∧ s • z = 0 := by
    intro p hp
    obtain ⟨a, ha⟩ := h ⟨p, hp⟩
    obtain ⟨b, hb⟩ := flt_chart_range J i I z
    obtain ⟨w, rfl⟩ := hb (max a b) (le_max_right _ _)
    rw [flt_square] at hz
    have h1 := congrArg (TensorProduct.rid A _) hz
    rw [flt_rid_natural] at h1
    replace h1 := h1.trans (TensorProduct.rid A _).map_zero
    obtain ⟨k, hk⟩ := flt_toChart_zero J i _ _ h1
    rw [← flt_rid_natural] at hk
    replace hk := (TensorProduct.rid A _).map_eq_zero_iff.mp hk
    rw [← flt_square] at hk
    obtain ⟨s, hs, h2⟩ := flt_kill _ p
      (flt_flat_local _ ⟨p, hp⟩ (ha _ ((le_max_left a b).trans (Nat.le_add_right _ k)))) I _ hk
    refine ⟨s, hs, ?_⟩
    rw [← flt_toChart_shift J i (max a b) k, LinearMap.rTensor_comp, LinearMap.comp_apply,
      ← map_smul, h2, map_zero]
  by_contra hne
  have h1 : LinearMap.ker (LinearMap.toSpanSingleton A _ z) ≠ ⊤ := by
    intro h2
    refine hne ?_
    have h3 : (1 : A) ∈ LinearMap.ker (LinearMap.toSpanSingleton A _ z) := h2 ▸ Submodule.mem_top
    rwa [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, one_smul] at h3
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h1
  obtain ⟨s, hs, h2⟩ := key M hM.isPrime
  exact hs (hle (LinearMap.mem_ker.mpr h2))

/-! The other direction: the relations of a flat family in large degrees -/

variable {J} (p : Ideal A)

private theorem flt_smul_mul (c : MvPolynomial (Fin (m + 1)) A)
    (N : Ideal (MvPolynomial (Fin (m + 1)) A)) {f : MvPolynomial (Fin (m + 1)) A}
    (hf : f ∈ p • N.restrictScalars A) : c * f ∈ p • N.restrictScalars A := by
  have h := Submodule.mem_map_of_mem (f := LinearMap.mulLeft A c) hf
  rw [Submodule.map_smul''] at h
  refine flt_smul_mono p ?_ h
  rintro _ ⟨g, hg, rfl⟩
  exact N.mul_mem_left c hg

private theorem flt_smul_component (N : Submodule A (MvPolynomial (Fin (m + 1)) A)) (n : ℕ)
    (hN : ∀ f ∈ N, homogeneousComponent n f ∈ N) {f : MvPolynomial (Fin (m + 1)) A}
    (hf : f ∈ p • N) : homogeneousComponent n f ∈ p • N := by
  have h := Submodule.mem_map_of_mem (f := homogeneousComponent n) hf
  rw [Submodule.map_smul''] at h
  refine flt_smul_mono p ?_ h
  rintro _ ⟨g, hg, rfl⟩
  exact hN g hg

private theorem flt_relation_hom (hflat : Module.Flat A (fltChart J i)) {d : ℕ}
    {f : MvPolynomial (Fin (m + 1)) A} (hd : f ∈ homogeneousSubmodule (Fin (m + 1)) A d)
    (hfJ : f ∈ J) (hf : f ∈ p • (⊤ : Submodule A (MvPolynomial (Fin (m + 1)) A))) :
    ∃ N, X i ^ N * f ∈ p • J.restrictScalars A := by
  obtain ⟨a, ha, hsum⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum p id f).mp
    (by rwa [Set.range_id, Submodule.span_univ])
  let g : a.support → MvPolynomial (Fin (m + 1)) A := fun j => homogeneousComponent d j.1
  have hg : ∀ j, g j ∈ homogeneousSubmodule (Fin (m + 1)) A d := fun j =>
    homogeneousComponent_mem d _
  have hfg : f = ∑ j, a j.1 • g j := by
    have h1 := homogeneousComponent_of_mem (m := d) hd
    rw [ite_eq_left rfl, ← hsum, Finsupp.sum, map_sum] at h1
    rw [← hsum, Finsupp.sum, ← h1, ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  let y : a.support → fltChart J i := fun j =>
    fltToChart J i d ⟨_, flt_piece_mem J (hg j)⟩
  have hy : ∑ j, a j.1 • y j = 0 := by
    have h1 : ∑ j, a j.1 • (⟨_, flt_piece_mem J (hg j)⟩ : fltPiece J d) = 0 := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      have h2 := Ideal.Quotient.eq_zero_iff_mem.mpr hfJ
      rw [hfg, map_sum] at h2
      exact h2
    have h2 := congrArg (fltToChart J i d) h1
    rw [map_sum, map_zero] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm
  obtain ⟨k, b, z, hyz, hb⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hy
  have hz : ∀ l, ∃ (e : ℕ) (h : MvPolynomial (Fin (m + 1)) A),
      algebraMap _ _ (Ideal.Quotient.mk J (X i)) ^ e *
        (z l : Localization.Away (Ideal.Quotient.mk J (X i))) =
          algebraMap _ _ (Ideal.Quotient.mk J h) := by
    intro l
    obtain ⟨e, _, ⟨h, _, rfl⟩, he⟩ := (z l).2
    exact ⟨e, h, he⟩
  choose e h he using hz
  let E := ∑ l, e l
  let H : Fin k → MvPolynomial (Fin (m + 1)) A := fun l => X i ^ (E - e l) * h l
  have hH : ∀ l, algebraMap _ _ (Ideal.Quotient.mk J (X i)) ^ E *
      (z l : Localization.Away (Ideal.Quotient.mk J (X i))) =
        algebraMap _ _ (Ideal.Quotient.mk J (H l)) := by
    intro l
    have h1 : e l ≤ E := Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ l)
    rw [map_mul, map_mul, map_pow, map_pow, ← he, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h1]
  let W : a.support → MvPolynomial (Fin (m + 1)) A := fun j =>
    X i ^ E * g j - X i ^ d * ∑ l, b j l • H l
  have hW : ∀ j, ∃ N, X i ^ N * W j ∈ J := by
    intro j
    have h1 : algebraMap _ (Localization.Away (Ideal.Quotient.mk J (X i)))
        (Ideal.Quotient.mk J (W j)) = 0 := by
      have h2 : algebraMap _ (Localization.Away (Ideal.Quotient.mk J (X i)))
          (Ideal.Quotient.mk J (∑ l, b j l • H l)) =
            algebraMap _ _ (Ideal.Quotient.mk J (X i)) ^ E * (y j).1 := by
        rw [hyz j, map_sum, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [SetLike.val_smul, mul_smul_comm, hH]
        exact map_smul ((IsScalarTower.toAlgHom A (MvPolynomial (Fin (m + 1)) A ⧸ J)
          (Localization.Away (Ideal.Quotient.mk J (X i)))).comp (Ideal.Quotient.mkₐ A J))
            (b j l) (H l)
      rw [map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, h2, map_pow, map_pow, map_pow,
        map_pow, ← flt_toChart_mul J i d ⟨_, flt_piece_mem J (hg j)⟩]
      ring
    obtain ⟨⟨_, N, rfl⟩, hN⟩ := (IsLocalization.map_eq_zero_iff
      (Submonoid.powers (Ideal.Quotient.mk J (X i))) _ _).mp h1
    refine ⟨N, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    rw [map_mul, map_pow]
    exact hN
  choose N hN using hW
  have hrel : ∑ j, a j.1 • ∑ l, b j l • H l = 0 := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [← Finset.sum_smul, hb l, zero_smul]
  have hfW : X i ^ (∑ j, N j) * (X i ^ E * f) = ∑ j, a j.1 • (X i ^ (∑ j, N j) * W j) := by
    have h1 : ∑ j, a j.1 • W j = X i ^ E * f := by
      simp only [W, smul_sub, ← mul_smul_comm]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hrel, ← hfg, mul_zero,
        sub_zero]
    rw [← h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_smul_comm _ _ _
  refine ⟨(∑ j, N j) + E, ?_⟩
  rw [pow_add, mul_assoc, hfW]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem_smul (ha j.1) ?_
  have h1 : N j ≤ ∑ j, N j := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j)
  change X i ^ (∑ j, N j) * W j ∈ J
  rw [← Nat.sub_add_cancel h1, pow_add, mul_assoc]
  exact J.mul_mem_left _ (hN j)

private theorem flt_relation (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) A))
    (hflat : Module.Flat A (fltChart J i)) {f : MvPolynomial (Fin (m + 1)) A}
    (hfJ : f ∈ J) (hf : f ∈ p • (⊤ : Submodule A (MvPolynomial (Fin (m + 1)) A))) :
    ∃ N, X i ^ N * f ∈ p • J.restrictScalars A := by
  have h : ∀ d, ∃ N, X i ^ N * homogeneousComponent d f ∈ p • J.restrictScalars A := fun d =>
    flt_relation_hom i p hflat (homogeneousComponent_mem d f)
      (homogeneousComponent_mem_of_mem hJ hfJ d)
      (flt_smul_component p ⊤ d (fun _ _ => Submodule.mem_top) hf)
  choose N hN using h
  refine ⟨∑ d ∈ Finset.range (f.totalDegree + 1), N d, ?_⟩
  nth_rewrite 2 [← sum_homogeneousComponent f]
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Nat.sub_add_cancel (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) hd), pow_add,
    mul_assoc]
  exact flt_smul_mul p _ J (hN d)

private theorem flt_relation_large [IsNoetherianRing A]
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) A))
    (hflat : ∀ i, Module.Flat A (fltChart J i)) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ f ∈ homogeneousSubmodule (Fin (m + 1)) A n, f ∈ J →
        f ∈ p • (⊤ : Submodule A (MvPolynomial (Fin (m + 1)) A)) →
          f ∈ p • J.restrictScalars A := by
  let Q : Ideal (MvPolynomial (Fin (m + 1)) A) :=
    { carrier := {f | f ∈ J ∧ f ∈ p • (⊤ : Submodule A (MvPolynomial (Fin (m + 1)) A))}
      zero_mem' := ⟨zero_mem _, zero_mem _⟩
      add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
      smul_mem' := fun c f hf => ⟨J.mul_mem_left c hf.1, flt_smul_mul p c ⊤ hf.2⟩ }
  let K : Ideal (MvPolynomial (Fin (m + 1)) A) :=
    { carrier := {c | ∀ f ∈ Q, c * f ∈ p • J.restrictScalars A}
      zero_mem' := fun f _ => by
        rw [zero_mul]
        exact zero_mem _
      add_mem' := fun ha hb f hf => by
        rw [add_mul]
        exact add_mem (ha f hf) (hb f hf)
      smul_mem' := fun c a ha f hf => by
        rw [smul_eq_mul, mul_assoc]
        exact flt_smul_mul p c J (ha f hf) }
  obtain ⟨s, hs⟩ : Q.FG := IsNoetherian.noetherian Q
  have h1 : idealOfVars (Fin (m + 1)) A ≤ K.radical := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have h2 : ∀ f : s, ∃ N, X i ^ N * f.1 ∈ p • J.restrictScalars A := fun f => by
      have h3 : f.1 ∈ Q := hs ▸ Submodule.subset_span f.2
      exact flt_relation i p hJ (hflat i) h3.1 h3.2
    choose N hN using h2
    refine ⟨∑ f, N f, fun f hf => ?_⟩
    rw [← hs] at hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      rw [← Nat.sub_add_cancel (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ ⟨f, hf⟩)), pow_add, mul_assoc]
      exact flt_smul_mul p _ J (hN ⟨f, hf⟩)
    | zero =>
      rw [mul_zero]
      exact zero_mem _
    | add x y _ _ hx hy =>
      rw [mul_add]
      exact add_mem hx hy
    | smul c x _ hx =>
      rw [smul_eq_mul, mul_left_comm]
      exact flt_smul_mul p c J hx
  obtain ⟨M, hM⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h1 (IsNoetherian.noetherian _)
  refine ⟨M + ∑ f ∈ s, f.totalDegree + 1, fun n hn u hu huJ hup => ?_⟩
  have huQ : u ∈ Submodule.span (MvPolynomial (Fin (m + 1)) A)
      (s : Set (MvPolynomial (Fin (m + 1)) A)) := by
    have h2 : u ∈ Q := ⟨huJ, hup⟩
    rwa [← hs] at h2
  obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp huQ
  have h2 := homogeneousComponent_of_mem (m := n) hu
  rw [ite_eq_left rfl] at h2
  rw [← h2, ← hc, map_sum]
  refine Submodule.sum_mem _ fun f hf => ?_
  have hfQ : f ∈ Q := hs ▸ Submodule.subset_span hf
  let lo := ∑ e ∈ Finset.range M, homogeneousComponent e (c f)
  have hlo : lo.totalDegree ≤ M := by
    refine totalDegree_finsetSum_le fun e he => ?_
    exact ((homogeneousComponent_mem e (c f)).totalDegree_le).trans (Finset.mem_range.mp he).le
  have hhi : c f - lo ∈ idealOfVars (Fin (m + 1)) A ^ M := by
    rw [mem_pow_idealOfVars_iff]
    intro x hx
    by_contra hlt
    refine (mem_support_iff.mp hx) ?_
    rw [coeff_sub, coeff_sum]
    simp only [coeff_homogeneousComponent]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (not_le.mp hlt)), sub_self]
  have h3 : c f • f = lo * f + (c f - lo) * f := by
    rw [smul_eq_mul]
    ring
  have h4 : homogeneousComponent n (lo * f) = 0 := by
    refine homogeneousComponent_eq_zero n _ ((totalDegree_mul _ _).trans_lt ?_)
    have := Finset.single_le_sum (f := fun f : MvPolynomial (Fin (m + 1)) A => f.totalDegree)
      (fun _ _ => Nat.zero_le _) hf
    omega
  rw [h3, map_add, h4, zero_add]
  exact flt_smul_component p _ n (fun g hg => homogeneousComponent_mem_of_mem hJ hg n)
    (hM hhi f hfQ)

private theorem flt_rank_large [IsDomain A] [IsNoetherianRing A]
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) A))
    (hflat : ∀ i, Module.Flat A (fltChart J i)) (p : PrimeSpectrum A) : ∃ n₀ : ℕ, ∀ n ≥ n₀,
      fltFibreRank (fltPiece J n) p = fltFibreRank (fltPiece J n) (⊥ : PrimeSpectrum A) := by
  obtain ⟨n₀, h⟩ := flt_relation_large p.asIdeal hJ hflat
  refine ⟨n₀, fun n hn => ?_⟩
  have hF : Module.Finite A (homogeneousSubmodule (Fin (m + 1)) A n) :=
    .of_fg (homogeneousSubmodule_fg (Fin (m + 1)) A n)
  have hF1 : Module.Flat A (homogeneousSubmodule (Fin (m + 1)) A n) :=
    .of_retract (homogeneousSubmodule (Fin (m + 1)) A n).subtype
      ((homogeneousComponent n).codRestrict _ (homogeneousComponent_mem n)) <|
      LinearMap.ext fun s => Subtype.ext <|
        (homogeneousComponent_of_mem s.2).trans (ite_eq_left rfl)
  let g : homogeneousSubmodule (Fin (m + 1)) A n →ₗ[A] fltPiece J n :=
    (Ideal.Quotient.mkₐ A J).toLinearMap.submoduleMap _
  have hker : ∀ f : homogeneousSubmodule (Fin (m + 1)) A n, f ∈ LinearMap.ker g ↔ f.1 ∈ J := by
    intro f
    rw [LinearMap.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
    exact Subtype.ext_iff
  refine flt_rank_of_relations g (LinearMap.submoduleMap_surjective _ _) p fun l hl => ?_
  have h1 : l.1.1 ∈ p.asIdeal • (⊤ : Submodule A (MvPolynomial (Fin (m + 1)) A)) := by
    have h2 := Submodule.mem_map_of_mem
      (f := (homogeneousSubmodule (Fin (m + 1)) A n).subtype) hl
    rw [Submodule.map_smul''] at h2
    exact flt_smul_mono _ le_top h2
  have h2 := h n hn l.1.1 l.1.2 ((hker _).mp l.2) h1
  let ρ : J.restrictScalars A →ₗ[A] LinearMap.ker g :=
    (((homogeneousComponent n).comp (J.restrictScalars A).subtype).codRestrict
      (homogeneousSubmodule (Fin (m + 1)) A n) fun f => homogeneousComponent_mem n _).codRestrict
      (LinearMap.ker g) fun f => (hker _).mpr (homogeneousComponent_mem_of_mem hJ f.2 n)
  have h3 : p.asIdeal • J.restrictScalars A = (p.asIdeal •
      (⊤ : Submodule A (J.restrictScalars A))).map (J.restrictScalars A).subtype := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
  rw [h3] at h2
  obtain ⟨j, hj, hjl⟩ := h2
  have h4 := Submodule.mem_map_of_mem (f := ρ) hj
  rw [Submodule.map_smul''] at h4
  have h5 : ρ j = l := by
    refine Subtype.ext (Subtype.ext ?_)
    change homogeneousComponent n (j : MvPolynomial (Fin (m + 1)) A) = l.1.1
    have h6 : (j : MvPolynomial (Fin (m + 1)) A) = l.1.1 := hjl
    rw [h6, homogeneousComponent_of_mem l.1.2, ite_eq_left rfl]
  rw [← h5]
  exact flt_smul_mono _ le_top h4

/-- **Theorem (Hilbert polynomials in flat families).** Let `A` be a Noetherian domain and
`S = A[x₀, …, xₘ] / J`, where `J` is a homogeneous ideal and each `xᵢ` has degree `1`. For a prime
`p` of `A` let `P_p` be the Hilbert polynomial of `S(p) = S ⊗ k(p)`. The projective family of `S` is
flat over `A`, that is, for each `i` the elements of degree `0` of `S_{xᵢ}` form a flat `A`-module,
if and only if the polynomials `P_p` are the same for all primes `p`.

In Lean: the elements of degree `0` of `S_{xᵢ}` are `fltChart J i`. The dimension of `S(p)_n` is
`fltFibreRank (fltPiece J n) p`, as in `flt_hilbert`, and `P_p` is given by its property that it has
this value for all large `n`. There is one such polynomial by Chapter 9. The book cites the theorem
without a proof, and the proof is given here. -/
@[book "thm:flt-hilbert-polynomial"]
theorem flt_hilbert_polynomial [IsDomain A] [IsNoetherianRing A]
    (hJ : J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) A))
    (P : PrimeSpectrum A → Polynomial ℚ)
    (hP : ∀ p, HsamEventually (fun n => fltFibreRank (fltPiece J n) p) (P p)) :
    (∀ i, Module.Flat A (fltChart J i)) ↔ ∀ p q, P p = P q := by
  constructor
  · intro h
    have h1 : ∀ p, P p = P (⊥ : PrimeSpectrum A) := by
      intro p
      obtain ⟨a, ha⟩ := flt_rank_large hJ h p
      obtain ⟨b, hb⟩ := hP p
      refine hsam_eventually_unique
        (h := fun n => fltFibreRank (fltPiece J n) (⊥ : PrimeSpectrum A))
        ⟨max a b, fun n hn => ?_⟩ (hP ⊥)
      exact (congrArg Nat.cast (ha n (le_of_max_le_left hn))).symm.trans
        (hb n (le_of_max_le_right hn))
    intro p q
    rw [h1 p, h1 q]
  · intro h i
    refine flt_chart_flat J i fun p => ?_
    obtain ⟨a, ha⟩ := hP p
    obtain ⟨b, hb⟩ := hP ⊥
    refine ⟨max a b, fun n hn => ?_⟩
    have h1 := (ha n (le_of_max_le_left hn)).trans
      ((congrArg _ (h p ⊥)).trans (hb n (le_of_max_le_right hn)).symm)
    exact Nat.cast_injective (R := ℚ) h1

end Families

end Math3.A7
