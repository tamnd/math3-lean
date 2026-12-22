/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Dynamics.Newton
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.ReesAlgebra
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Math3.A7.Ch01PrimeSpectrum

/-!
# A7 Chapter 8: Completion

The statements of Chapter 8 of A7 Commutative Algebra. The completion `M̂` of a module `M` at an
ideal `I` is Mathlib's `AdicCompletion I M`, the module of the compatible families in the quotients
`M / I^n M`. The submodule `I^n M` is `I ^ n • ⊤`. A filtration is Mathlib's `Ideal.Filtration`.

All the statements of the chapter with a label are stated here.
-/

namespace Math3.A7

open Polynomial TensorProduct

universe u v w

/-! ### Filtrations and the adic topology -/

/-- A filtration of a module `M` is a chain `M = M_0 ⊇ M_1 ⊇ M_2 ⊇ ...` of submodules. It is an
`I`-filtration if `I M_n ⊆ M_{n+1}` for each `n`.

In Lean: Mathlib's `Ideal.Filtration`, the `I`-filtrations. The condition `M_0 = M` is not a part
of it, and a statement that needs it has it as an assumption. A filtration without an ideal is the
case `I = 0`. -/
@[book "def:acmp-filtration"]
abbrev AcmpFiltration {A : Type u} [CommRing A] (I : Ideal A) (M : Type v) [AddCommGroup M]
    [Module A M] : Type v :=
  I.Filtration M

/-- The `I`-adic topology on a module `M` is the topology given by the filtration `I^n M`.

In Lean: Mathlib's `Ideal.adicModuleTopology`, in which the submodules `I^n M` are a basis of the
neighbourhoods of zero. -/
@[book "def:acmp-adic-topology"]
abbrev acmpAdicTopology {A : Type u} [CommRing A] (I : Ideal A) (M : Type v) [AddCommGroup M]
    [Module A M] : TopologicalSpace M :=
  I.adicModuleTopology M

/-- An `I`-filtration `(M_n)` is stable if there is a `c` with `I M_n = M_{n+1}` for all `n ≥ c`.

In Lean: Mathlib's `Ideal.Filtration.Stable`. -/
@[book "def:acmp-stable"]
abbrev AcmpStable {A : Type u} [CommRing A] {I : Ideal A} {M : Type v} [AddCommGroup M]
    [Module A M] (F : AcmpFiltration I M) : Prop :=
  F.Stable

section Topology

variable {A : Type u} [CommRing A] (I : Ideal A) (M : Type v) [AddCommGroup M] [Module A M]

/-- The submodules `I^n M` are a basis of the neighbourhoods of zero in the `I`-adic topology. -/
theorem acmp_nhds_zero :
    (@nhds M (acmpAdicTopology I M) 0).HasBasis (fun _ : ℕ => True)
      fun n => ((I ^ n • ⊤ : Submodule A M) : Set M) := by
  let _ : TopologicalSpace A := I.adic_basis.topology
  refine ⟨fun U => ?_⟩
  rw [(I.ringFilterBasis.moduleFilterBasis
    (I.adic_module_basis M)).toAddGroupFilterBasis.nhds_zero_hasBasis.mem_iff]
  constructor
  · rintro ⟨V, ⟨i, rfl⟩, h⟩
    exact ⟨i, trivial, h⟩
  · rintro ⟨i, -, h⟩
    exact ⟨_, ⟨i, rfl⟩, h⟩

variable {I M}

/-- Two stable `I`-filtrations `(M_n)` and `(M'_n)` of `M` have bounded difference: there is a `c`
with `M_{n+c} ⊆ M'_n` and `M'_{n+c} ⊆ M_n` for all `n`. So both define the `I`-adic topology.

In Lean: the last sentence says that the submodules of a stable filtration are a basis of the
neighbourhoods of zero in the `I`-adic topology. -/
@[book "prop:acmp-same-topology"]
theorem acmp_same_topology (F F' : AcmpFiltration I M) (hF : AcmpStable F) (hF' : AcmpStable F')
    (h0 : F.N 0 = ⊤) (h0' : F'.N 0 = ⊤) :
    (∃ c, ∀ n, F.N (n + c) ≤ F'.N n ∧ F'.N (n + c) ≤ F.N n) ∧
      (@nhds M (acmpAdicTopology I M) 0).HasBasis (fun _ : ℕ => True)
        fun n => (F.N n : Set M) := by
  refine ⟨hF.bounded_difference hF' (h0.trans h0'.symm), ?_⟩
  obtain ⟨c, hc⟩ := hF.bounded_difference (I.stableFiltration_stable (⊤ : Submodule A M))
    (by simp [h0])
  refine (acmp_nhds_zero I M).to_hasBasis (fun n _ => ⟨n + c, trivial, ?_⟩)
    (fun n _ => ⟨n + c, trivial, ?_⟩)
  · exact (hc n).1
  · exact (hc n).2

end Topology

/-! ### The completion -/

/-- The `I`-adic completion of a module `M` is the inverse limit of the modules `M / I^n M`. For
`M = A` it is a ring `Â`, and `M̂` is an `Â`-module with the operations in each entry.

In Lean: Mathlib's `AdicCompletion`. Its families start at `n = 0`, where the quotient is zero. The
ring and the module structure are instances of Mathlib. -/
@[book "def:acmp-completion"]
abbrev AcmpCompletion {A : Type u} [CommRing A] (I : Ideal A) (M : Type v) [AddCommGroup M]
    [Module A M] : Type v :=
  AdicCompletion I M

section Compare

variable {A : Type u} [CommRing A] {I : Ideal A} {M : Type v} [AddCommGroup M] [Module A M]

/-- The inverse limit of the quotients `M / M_n` for a decreasing sequence of submodules. -/
def acmpLimit (F : ℕ → Submodule A M) (hF : Antitone F) : Submodule A (∀ n, M ⧸ F n) where
  carrier := { x | ∀ m n (h : m ≤ n), Submodule.factor (hF h) (x n) = x m }
  zero_mem' m n h := by rw [Pi.zero_apply, Pi.zero_apply, map_zero]
  add_mem' hx hy m n h := by rw [Pi.add_apply, Pi.add_apply, map_add, hx m n h, hy m n h]
  smul_mem' c x hx m n h := by rw [Pi.smul_apply, Pi.smul_apply, map_smul, hx m n h]

/-- The natural map from the `I`-adic completion to the limit of the quotients `M / M_n`, when
`I^n M ⊆ M_n` for each `n`. -/
def acmpCompare (F : ℕ → Submodule A M) (hF : Antitone F)
    (h : ∀ n, (I ^ n • ⊤ : Submodule A M) ≤ F n) : AdicCompletion I M →ₗ[A] acmpLimit F hF where
  toFun x := ⟨fun n => Submodule.factor (h n) (x.val n), fun m n hmn => by
    have h1 := x.2 hmn
    obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (x.1 n)
    rw [← ha] at h1
    change Submodule.factor (hF hmn) (Submodule.factor (h n) (x.1 n)) =
      Submodule.factor (h m) (x.1 m)
    rw [← h1, ← ha]
    rfl⟩
  map_add' x y := by
    ext n
    exact map_add (Submodule.factor (h n)) (x.val n) (y.val n)
  map_smul' c x := by
    ext n
    exact map_smul (Submodule.factor (h n)) c (x.val n)

/-- If `(M_n)` is a filtration with `I^n M ⊆ M_n` and `M_{n+c} ⊆ I^n M` for all `n`, then the
natural map from the completion `M̂` to the limit of the quotients `M / M_n` is an isomorphism.

In Lean: the map is bijective, and it is linear. -/
@[book "lem:acmp-compare"]
theorem acmp_compare (F : ℕ → Submodule A M) (hF : Antitone F)
    (h : ∀ n, (I ^ n • ⊤ : Submodule A M) ≤ F n) (c : ℕ)
    (hc : ∀ n, F (n + c) ≤ (I ^ n • ⊤ : Submodule A M)) :
    Function.Bijective (acmpCompare F hF h) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine AdicCompletion.ext fun n => ?_
    have h1 : Submodule.factor (h (n + c)) (x.1 (n + c)) = 0 :=
      congrFun (congrArg Subtype.val hx) (n + c)
    have h2 := x.2 (Nat.le_add_right n c)
    obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (x.1 (n + c))
    rw [← ha] at h1 h2
    have h3 : a ∈ F (n + c) := (Submodule.Quotient.mk_eq_zero _).mp h1
    refine h2.symm.trans ?_
    exact (Submodule.Quotient.mk_eq_zero _).mpr (hc n h3)
  · intro y
    refine ⟨⟨fun n => Submodule.factor (hc n) (y.1 (n + c)), fun {m n} hmn => ?_⟩, ?_⟩
    · have h1 := y.2 (m + c) (n + c) (Nat.add_le_add_right hmn c)
      obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (y.1 (n + c))
      change AdicCompletion.transitionMap I M hmn (Submodule.factor (hc n) (y.1 (n + c))) =
        Submodule.factor (hc m) (y.1 (m + c))
      rw [← ha] at h1
      rw [← h1, ← ha]
      rfl
    · refine Subtype.ext (funext fun n => ?_)
      have h1 := y.2 n (n + c) (Nat.le_add_right n c)
      obtain ⟨a, ha⟩ := Submodule.mkQ_surjective _ (y.1 (n + c))
      change Submodule.factor (h n) (Submodule.factor (hc n) (y.1 (n + c))) = y.1 n
      rw [← h1, ← ha]
      rfl

end Compare

/-- The completion of the polynomial ring `A[x_1, ..., x_n]` at the ideal `(x_1, ..., x_n)` is the
ring of formal power series.

In Lean: Mathlib's isomorphism, for a finite set `σ` of variables; it is the identity on the
polynomials. -/
@[book "prop:acmp-power-series"]
theorem acmp_power_series (A : Type u) [CommRing A] (σ : Type v) [Finite σ] :
    ∃ e : MvPowerSeries σ A ≃ₐ[MvPolynomial σ A]
        AdicCompletion (MvPolynomial.idealOfVars σ A) (MvPolynomial σ A),
      ∀ p : MvPolynomial σ A, e (p : MvPowerSeries σ A) = AdicCompletion.of _ _ p :=
  ⟨MvPowerSeries.toAdicCompletionAlgEquiv σ A, fun p => MvPowerSeries.toAdicCompletion_coe p⟩

/-- A module `M` is `I`-adically complete if the map `M → M̂` is an isomorphism.

In Lean: Mathlib's `IsAdicComplete`; `acmp_complete_iff` is the condition of the book. -/
@[book "def:acmp-complete-local"]
abbrev AcmpComplete {A : Type u} [CommRing A] (I : Ideal A) (M : Type v) [AddCommGroup M]
    [Module A M] : Prop :=
  IsAdicComplete I M

/-- A module is `I`-adically complete exactly when the map to its completion is bijective. -/
theorem acmp_complete_iff {A : Type u} [CommRing A] (I : Ideal A) (M : Type v) [AddCommGroup M]
    [Module A M] : AcmpComplete I M ↔ Function.Bijective (AdicCompletion.of I M) :=
  AdicCompletion.of_bijective_iff.symm

/-- A complete local ring is a local ring `A` that is complete for the topology of its maximal
ideal. -/
@[book "def:acmp-complete-local"]
class AcmpCompleteLocalRing (A : Type u) [CommRing A] : Prop extends IsLocalRing A where
  complete : IsAdicComplete (IsLocalRing.maximalIdeal A) A

/-- Let `I` be a finitely generated ideal and `M` a module. The kernel of `M̂ → M / I^n M` is
`I^n M̂`, so `M̂ / I^n M̂` is `M / I^n M`. The module `M̂` is `I`-adically complete, and the ring
`Â` is complete for the ideal `I Â`. -/
@[book "prop:acmp-complete"]
theorem acmp_complete {A : Type u} [CommRing A] (I : Ideal A) (hI : I.FG) (M : Type v)
    [AddCommGroup M] [Module A M] :
    (∀ n, LinearMap.ker (AdicCompletion.eval I M n) = I ^ n • ⊤) ∧
      (∀ n, Nonempty ((AdicCompletion I M ⧸ (I ^ n • ⊤ : Submodule A (AdicCompletion I M))) ≃ₗ[A]
        M ⧸ (I ^ n • ⊤ : Submodule A M))) ∧
      IsAdicComplete I (AdicCompletion I M) ∧
      IsAdicComplete (I.map (algebraMap A (AdicCompletion I A))) (AdicCompletion I A) := by
  refine ⟨fun n => (AdicCompletion.pow_smul_top_eq_ker_eval hI).symm, fun n => ?_,
    AdicCompletion.isAdicComplete hI, AdicCompletion.isAdicComplete_self I hI⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ (AdicCompletion.pow_smul_top_eq_ker_eval hI)).trans
    ((AdicCompletion.eval I M n).quotKerEquivOfSurjective (AdicCompletion.eval_surjective I M n))⟩

section Local

variable {A : Type u} [CommRing A] (m : Ideal A) [m.IsMaximal]

/-- An element of the completion at a maximal ideal is a unit if its image in the residue field is
not zero. -/
theorem acmp_isUnit (x : AdicCompletion m A) (hx : AdicCompletion.evalOneₐ m x ≠ 0) :
    IsUnit x := by
  obtain ⟨f, rfl⟩ := AdicCompletion.mk_surjective m A x
  have hstep : ∀ n k, n ≤ k → f n - f k ∈ m ^ n := fun n k hnk => by
    have h := SModEq.sub_mem.mp (f.2 hnk)
    rwa [smul_eq_mul, Ideal.mul_top] at h
  have h1 : f 1 ∉ m := fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have hf : ∀ n, 1 ≤ n → f n ∉ m := fun n hn h => h1 (by
    have h2 := hstep 1 n hn
    rw [pow_one] at h2
    simpa using m.add_mem h2 h)
  have hinv : ∀ n, ∃ b, f n * b - 1 ∈ m ^ n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, by simp⟩
    · obtain ⟨y, i, hi, hyi⟩ := Ideal.IsMaximal.exists_inv ‹m.IsMaximal› (hf n hn)
      obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow 1 i n
      refine ⟨y * c, ?_⟩
      have h2 : f n * (y * c) - 1 = -i ^ n := by
        rw [one_pow] at hc
        linear_combination c * hyi - hc
      rw [h2]
      exact neg_mem (Ideal.pow_mem_pow hi n)
  choose b hb using hinv
  have hbc : ∀ n, b n ≡ b (n + 1) [SMOD (m ^ n • ⊤ : Submodule A A)] := by
    intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have h2 := hstep n (n + 1) n.le_succ
    have h3 := hb n
    have h4 := Ideal.pow_le_pow_right n.le_succ (hb (n + 1))
    have h5 : b n - b (n + 1) = b (n + 1) * (f n * b n - 1) - b n * (f (n + 1) * b (n + 1) - 1) -
        b n * b (n + 1) * (f n - f (n + 1)) := by ring
    rw [h5]
    exact sub_mem (sub_mem (Ideal.mul_mem_left _ _ h3) (Ideal.mul_mem_left _ _ h4))
      (Ideal.mul_mem_left _ _ h2)
  refine IsUnit.of_mul_eq_one
    (AdicCompletion.mk m A (AdicCompletion.AdicCauchySequence.mk m A b hbc)) ?_
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [map_mul, map_one, AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, ← map_mul,
    ← map_one (Ideal.Quotient.mk (m ^ n))]
  exact Ideal.Quotient.eq.mpr (hb n)

/-- The completion of a ring at a maximal ideal is a local ring. -/
theorem acmp_isLocalRing : IsLocalRing (AdicCompletion m A) := by
  have hn : Nontrivial (A ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsMaximal.ne_top ‹_›)
  have : Nontrivial (AdicCompletion m A) :=
    (AdicCompletion.evalOneₐ m).toRingHom.domain_nontrivial
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases h : AdicCompletion.evalOneₐ m a = 0
  · refine Or.inr (acmp_isUnit m _ ?_)
    rw [map_sub, map_one, h, sub_zero]
    exact one_ne_zero
  · exact Or.inl (acmp_isUnit m _ h)

/-- Let `Â` be the completion of a ring `A` at a maximal ideal `m`. (1) `Â` is local, its maximal
ideal is the kernel of `Â → A/m`, and its residue field is `A/m`. (2) If `m` is finitely generated,
then the maximal ideal is `m Â`, and `Â` is a complete local ring. -/
@[book "prop:acmp-local"]
theorem acmp_local :
    ∃ _ : IsLocalRing (AdicCompletion m A),
      (IsLocalRing.maximalIdeal (AdicCompletion m A) =
          RingHom.ker (AdicCompletion.evalOneₐ m).toRingHom ∧
        Nonempty (IsLocalRing.ResidueField (AdicCompletion m A) ≃+* A ⧸ m)) ∧
      (m.FG → IsLocalRing.maximalIdeal (AdicCompletion m A) =
          m.map (algebraMap A (AdicCompletion m A)) ∧
        AcmpCompleteLocalRing (AdicCompletion m A)) := by
  have hl := acmp_isLocalRing m
  have hn : Nontrivial (A ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr (Ideal.IsMaximal.ne_top ‹_›)
  have hker : IsLocalRing.maximalIdeal (AdicCompletion m A) =
      RingHom.ker (AdicCompletion.evalOneₐ m).toRingHom := by
    ext x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, RingHom.mem_ker]
    constructor
    · intro h
      by_contra h0
      exact h (acmp_isUnit m x h0)
    · intro h0 h
      have h1 := h.map (AdicCompletion.evalOneₐ m).toRingHom
      rw [h0] at h1
      exact not_isUnit_zero h1
  refine ⟨hl, ⟨hker, ⟨(Ideal.quotEquivOfEq hker).trans
    (RingHom.quotientKerEquivOfSurjective (AdicCompletion.evalOneₐ_surjective m))⟩⟩,
    fun hm => ?_⟩
  have hmap := hker.trans (AdicCompletion.ker_evalOneₐ_eq_map m hm)
  refine ⟨hmap, ⟨?_⟩⟩
  rw [hmap]
  exact AdicCompletion.isAdicComplete_self m hm

end Local

/-! ### The Artin-Rees lemma -/

/-- The Rees algebra of an ideal `I` is the subring of the polynomials `∑ a_n t^n` in `A[t]` with
`a_n ∈ I^n` for each `n`.

In Lean: Mathlib's `reesAlgebra`, a subalgebra of `A[X]`. -/
@[book "def:acmp-rees-algebra"]
abbrev acmpRees {A : Type u} [CommRing A] (I : Ideal A) : Subalgebra A A[X] :=
  reesAlgebra I

/-- The Rees algebra of an ideal of a Noetherian ring is a Noetherian ring. -/
@[book "prop:acmp-rees-noetherian"]
theorem acmp_rees_noetherian (A : Type u) [CommRing A] [IsNoetherianRing A] (I : Ideal A) :
    IsNoetherianRing (acmpRees I) :=
  inferInstance

section ArtinRees

variable {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {M : Type v}
  [AddCommGroup M] [Module A M] [Module.Finite A M]

variable {I} in
/-- Let `A` be Noetherian and `M` a finitely generated module. An `I`-filtration `(M_n)` of `M` is
stable exactly when `M^* = ⊕ M_n` is a finitely generated module over the Rees algebra.

In Lean: `M^*` is Mathlib's `Ideal.Filtration.submodule`, the module of the polynomials `∑ x_n t^n`
with coefficients `x_n ∈ M_n`. -/
@[book "lem:acmp-stable-finite"]
theorem acmp_stable_finite (F : AcmpFiltration I M) : AcmpStable F ↔ F.submodule.FG :=
  (F.submodule_fg_iff_stable fun _ => IsNoetherian.noetherian _).symm

/-- The Artin-Rees lemma. Let `A` be Noetherian, `M` a finitely generated module and `N` a
submodule. The filtration `(N ∩ I^n M)` is stable. So there is a `c` with
`N ∩ I^n M = I^{n-c} (N ∩ I^c M)` for `n ≥ c`, and `I^n N ⊆ N ∩ I^n M ⊆ I^{n-c} N`.

In Lean: the submodules `N ∩ I^n M` are taken as submodules of `M`. -/
@[book "thm:acmp-artin-rees"]
theorem acmp_artin_rees (N : Submodule A M) :
    AcmpStable (I.trivialFiltration N ⊓ I.stableFiltration ⊤) ∧
      ∃ c, ∀ n ≥ c,
        N ⊓ (I ^ n • ⊤ : Submodule A M) = I ^ (n - c) • (N ⊓ (I ^ c • ⊤ : Submodule A M)) ∧
        I ^ n • N ≤ N ⊓ (I ^ n • ⊤ : Submodule A M) ∧
        N ⊓ (I ^ n • ⊤ : Submodule A M) ≤ I ^ (n - c) • N := by
  refine ⟨Ideal.Filtration.Stable.inter_left _ (I.stableFiltration_stable ⊤), ?_⟩
  obtain ⟨c, hc⟩ := I.exists_pow_inf_eq_pow_smul N
  refine ⟨c, fun n hn => ?_⟩
  have h1 : N ⊓ (I ^ n • ⊤ : Submodule A M) =
      I ^ (n - c) • (N ⊓ (I ^ c • ⊤ : Submodule A M)) := by
    rw [inf_comm, hc n hn, inf_comm]
  refine ⟨h1, le_inf Submodule.smul_le_right (smul_mono_right _ le_top), ?_⟩
  rw [h1]
  exact smul_mono_right _ inf_le_left

end ArtinRees

/-! ### Exactness -/

section Towers

variable {P : ℕ → Type u} {Q : ℕ → Type v} {R : ℕ → Type w} [∀ n, AddCommGroup (P n)]
  [∀ n, AddCommGroup (Q n)] [∀ n, AddCommGroup (R n)]

/-- The inverse limit of a tower of abelian groups. -/
def acmpTowerLimit (p : ∀ n, P (n + 1) →+ P n) : AddSubgroup (∀ n, P n) where
  carrier := { x | ∀ n, p n (x (n + 1)) = x n }
  zero_mem' n := by simp
  add_mem' hx hy n := by rw [Pi.add_apply, Pi.add_apply, map_add, hx n, hy n]
  neg_mem' hx n := by rw [Pi.neg_apply, Pi.neg_apply, map_neg, hx n]

/-- The map of the inverse limits given by a map of towers. -/
def acmpTowerMap {p : ∀ n, P (n + 1) →+ P n} {q : ∀ n, Q (n + 1) →+ Q n} (i : ∀ n, P n →+ Q n)
    (hi : ∀ n x, i n (p n x) = q n (i (n + 1) x)) : acmpTowerLimit p →+ acmpTowerLimit q where
  toFun x := ⟨fun n => i n (x.1 n), fun n => by rw [← hi, x.2 n]⟩
  map_zero' := Subtype.ext (funext fun n => map_zero (i n))
  map_add' x y := Subtype.ext (funext fun n => map_add (i n) (x.1 n) (y.1 n))

/-- Let `0 → P_n → Q_n → R_n → 0` be exact sequences of abelian groups that form three towers. If
each map `P_{n+1} → P_n` is surjective, then the sequence of the inverse limits is exact. -/
@[book "lem:acmp-limit"]
theorem acmp_limit {p : ∀ n, P (n + 1) →+ P n} {q : ∀ n, Q (n + 1) →+ Q n}
    {r : ∀ n, R (n + 1) →+ R n} (i : ∀ n, P n →+ Q n) (j : ∀ n, Q n →+ R n)
    (hi : ∀ n x, i n (p n x) = q n (i (n + 1) x)) (hj : ∀ n x, j n (q n x) = r n (j (n + 1) x))
    (hinj : ∀ n, Function.Injective (i n)) (hex : ∀ n, Function.Exact (i n) (j n))
    (hsurj : ∀ n, Function.Surjective (j n)) (hp : ∀ n, Function.Surjective (p n)) :
    Function.Injective (acmpTowerMap i hi) ∧
      Function.Exact (acmpTowerMap i hi) (acmpTowerMap j hj) ∧
      Function.Surjective (acmpTowerMap j hj) := by
  refine ⟨fun x y h => ?_, fun y => ⟨fun h => ?_, ?_⟩, fun z => ?_⟩
  · exact Subtype.ext (funext fun n => hinj n (congrFun (congrArg Subtype.val h) n))
  · have h1 : ∀ n, ∃ x, i n x = y.1 n := fun n =>
      (hex n (y.1 n)).mp (congrFun (congrArg Subtype.val h) n)
    choose x hx using h1
    refine ⟨⟨x, fun n => hinj n ?_⟩, Subtype.ext (funext hx)⟩
    rw [hi, hx, hx, y.2 n]
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (funext fun n => (hex n _).mpr ⟨x.1 n, rfl⟩)
  · have hstep : ∀ n (y : { y : Q n // j n y = z.1 n }),
        ∃ y' : { y : Q (n + 1) // j (n + 1) y = z.1 (n + 1) }, q n y'.1 = y.1 := by
      rintro n ⟨y, hy⟩
      obtain ⟨y', hy'⟩ := hsurj (n + 1) (z.1 (n + 1))
      have h1 : j n (q n y' - y) = 0 := by rw [map_sub, hj, hy', z.2 n, hy, sub_self]
      obtain ⟨x, hx⟩ := (hex n _).mp h1
      obtain ⟨x', rfl⟩ := hp n x
      refine ⟨⟨y' - i (n + 1) x', ?_⟩, ?_⟩
      · rw [map_sub, hy', (hex (n + 1) _).mpr ⟨x', rfl⟩, sub_zero]
      · change q n (y' - i (n + 1) x') = y
        rw [map_sub, ← hi, hx, sub_sub_cancel]
    choose s hs using hstep
    obtain ⟨y0, hy0⟩ := hsurj 0 (z.1 0)
    obtain ⟨y, hy⟩ : ∃ y : ∀ n, { y : Q n // j n y = z.1 n }, ∀ n, q n (y (n + 1)).1 = (y n).1 :=
      ⟨fun n => Nat.rec (motive := fun n => { y : Q n // j n y = z.1 n }) ⟨y0, hy0⟩
        (fun n y => s n y) n, fun n => hs n _⟩
    exact ⟨⟨fun n => (y n).1, hy⟩, Subtype.ext (funext fun n => (y n).2)⟩

end Towers

section Exact

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- Let `0 → N → M → L → 0` be an exact sequence of modules. (1) The map `M̂ → L̂` is surjective.
(2) If `A` is Noetherian and `M` is finitely generated, then `0 → N̂ → M̂ → L̂ → 0` is exact.

In Lean: `Function.Exact` is exactness in the middle. The modules are in the universe of the ring,
as in Mathlib. -/
@[book "thm:acmp-exact"]
theorem acmp_exact {N M L : Type u} [AddCommGroup N] [Module A N] [AddCommGroup M] [Module A M]
    [AddCommGroup L] [Module A L] (f : N →ₗ[A] M) (g : M →ₗ[A] L) (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Surjective (AdicCompletion.map I g) ∧
      (IsNoetherianRing A → Module.Finite A M →
        Function.Injective (AdicCompletion.map I f) ∧
          Function.Exact (AdicCompletion.map I f) (AdicCompletion.map I g) ∧
          Function.Surjective (AdicCompletion.map I g)) := by
  refine ⟨AdicCompletion.map_surjective I hg, fun _ _ => ?_⟩
  exact ⟨AdicCompletion.map_injective I hf, AdicCompletion.map_exact hf hfg hg,
    AdicCompletion.map_surjective I hg⟩

/-- Let `M` be a finitely generated module. The map `Â ⊗ M → M̂` is surjective. If `A` is
Noetherian, then it is an isomorphism. -/
@[book "prop:acmp-tensor"]
theorem acmp_tensor (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Function.Surjective (AdicCompletion.ofTensorProduct I M) ∧
      (IsNoetherianRing A → Function.Bijective (AdicCompletion.ofTensorProduct I M)) :=
  ⟨AdicCompletion.ofTensorProduct_surjective_of_finite I M,
    fun _ => AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian I M⟩

end Exact

/-! ### Completions are Noetherian -/

section Noetherian

variable {R : Type u} [CommRing R]

/-- The associated graded ring of an ideal `a`, the sum of the quotients `a^n / a^{n+1}`.

In Lean: the quotient of the Rees algebra `⊕ a^n t^n` by the ideal generated by `a`, which consists
of the polynomials with coefficients in `a^{n+1}` at `t^n`. -/
abbrev acmpGraded (a : Ideal R) : Type u :=
  reesAlgebra a ⧸ a.map (algebraMap R (reesAlgebra a))

/-- If the associated graded ring is Noetherian, then each ideal `J` of `R` has finitely many
elements `g_s ∈ J ∩ a^{d_s}` with the following property. Each `x ∈ J ∩ a^n` is a sum
`∑ c_s g_s` modulo `a^{n+1}`, with `c_s ∈ a^{n - d_s}`. -/
theorem acmp_initial (a : Ideal R) [IsNoetherianRing (acmpGraded a)] (J : Ideal R) :
    ∃ S : Finset { p : ℕ × R // p.2 ∈ J ∧ p.2 ∈ a ^ p.1 },
      ∀ n x, x ∈ J → x ∈ a ^ n → ∃ c : { p : ℕ × R // p.2 ∈ J ∧ p.2 ∈ a ^ p.1 } → R,
        (∀ s, c s ∈ a ^ (n - s.1.1)) ∧ x - ∑ s ∈ S, c s * s.1.2 ∈ a ^ (n + 1) := by
  classical
  let mo : { p : ℕ × R // p.2 ∈ J ∧ p.2 ∈ a ^ p.1 } → reesAlgebra a := fun p =>
    ⟨monomial p.1.1 p.1.2, reesAlgebra.monomial_mem.mpr p.2.2⟩
  let h : { p : ℕ × R // p.2 ∈ J ∧ p.2 ∈ a ^ p.1 } → acmpGraded a := fun p =>
    Ideal.Quotient.mk _ (mo p)
  obtain ⟨T, hT, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range h)).mp
    (IsNoetherian.noetherian (Submodule.span (acmpGraded a) (Set.range h)))
  rw [← Set.image_univ] at hT
  obtain ⟨S, -, rfl⟩ := Finset.subset_set_image_iff.mp hT
  refine ⟨S, fun n x hxJ hxn => ?_⟩
  have h1 : h ⟨(n, x), hxJ, hxn⟩ ∈ Submodule.span (acmpGraded a) (h '' (S : Set _)) := by
    rw [← Finset.coe_image, ← hspan]
    exact Submodule.subset_span ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).mp h1
  choose r hr using fun s => Ideal.Quotient.mk_surjective (c s)
  have h2 : (⟨monomial n x, reesAlgebra.monomial_mem.mpr hxn⟩ : reesAlgebra a) -
      ∑ s ∈ S, r s * mo s ∈ a.map (algebraMap R (reesAlgebra a)) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, sub_eq_zero]
    refine hc.symm.trans (Finset.sum_congr rfl fun s _ => ?_)
    rw [map_mul, hr, smul_eq_mul]
  have h3 := (mem_map_algebraMap_reesAlgebra_iff _).mp h2 n
  refine ⟨fun s => if s.1.1 ≤ n then (r s).1.coeff (n - s.1.1) else 0, fun s => ?_, ?_⟩
  · by_cases hs : s.1.1 ≤ n
    · simp only [hs, ite_true]
      exact (mem_reesAlgebra_iff a _).mp (r s).2 _
    · simp only [hs, ite_false]
      exact zero_mem _
  · have h4 : ((⟨monomial n x, reesAlgebra.monomial_mem.mpr hxn⟩ : reesAlgebra a) -
        ∑ s ∈ S, r s * mo s).1 = monomial n x - ∑ s ∈ S, (r s).1 * monomial s.1.1 s.1.2 := by
      rw [AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finsetSum]
      rfl
    rw [h4, coeff_sub, coeff_monomial_same, finsetSum_coeff] at h3
    convert h3 using 3 with s _
    by_cases hs : s.1.1 ≤ n
    · simp only [hs, ite_true]
      conv_rhs => rw [← Nat.sub_add_cancel hs]
      rw [coeff_mul_monomial]
    · simp only [hs, ite_false, zero_mul]
      rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, coeff_mul_X_pow', ite_eq_right hs]

/-- Let `R` be complete for an ideal `a`. If the associated graded ring of `a` is Noetherian, then
`R` is Noetherian.

In Lean: the graded ring is `acmpGraded a`, a quotient of the Rees algebra. -/
@[book "lem:acmp-graded"]
theorem acmp_graded (a : Ideal R) [IsAdicComplete a R] [IsNoetherianRing (acmpGraded a)] :
    IsNoetherianRing R := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro J
  obtain ⟨S, hS⟩ := acmp_initial a J
  suffices h : J = Ideal.span ((S.image fun s => s.1.2 : Finset R) : Set R) from ⟨_, h.symm⟩
  refine le_antisymm (fun x hx => ?_) (Ideal.span_le.mpr ?_)
  swap
  · intro y hy
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hy
    exact s.2.1
  choose c hc1 hc2 using fun n (y : { y : R // y ∈ J ∧ y ∈ a ^ n }) => hS n y.1 y.2.1 y.2.2
  let rem : ∀ n, { y : R // y ∈ J ∧ y ∈ a ^ n } := fun n =>
    Nat.rec (motive := fun n => { y : R // y ∈ J ∧ y ∈ a ^ n }) ⟨x, hx, by simp⟩
      (fun n y => ⟨y.1 - ∑ s ∈ S, c n y s * s.1.2,
        J.sub_mem y.2.1 (J.sum_mem fun s _ => J.mul_mem_left _ s.2.1), hc2 n y⟩) n
  let C : ℕ → { p : ℕ × R // p.2 ∈ J ∧ p.2 ∈ a ^ p.1 } → R := fun n s =>
    ∑ k ∈ Finset.range n, c k (rem k) s
  have hrem : ∀ n, (rem n).1 = x - ∑ s ∈ S, C n s * s.1.2 := by
    intro n
    induction n with
    | zero => simp [rem, C]
    | succ n ih =>
      have h1 : (rem (n + 1)).1 = (rem n).1 - ∑ s ∈ S, c n (rem n) s * s.1.2 := rfl
      rw [h1, ih, sub_sub, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [C]
      rw [Finset.sum_range_succ, add_mul]
  let D := S.sup fun s => s.1.1
  have hlim : ∀ s ∈ S, ∃ L, ∀ n, C (n + D) s - L ∈ a ^ n := by
    intro s hs
    have hcau : AdicCompletion.IsAdicCauchy a R fun n => C (n + D) s := by
      rw [AdicCompletion.isAdicCauchy_iff]
      intro n
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      have h1 : C (n + 1 + D) s = C (n + D) s + c (n + D) (rem (n + D)) s := by
        rw [Nat.add_right_comm]
        exact Finset.sum_range_succ _ _
      rw [h1, sub_add_cancel_left]
      have h2 : s.1.1 ≤ D := Finset.le_sup (f := fun s => s.1.1) hs
      exact neg_mem (Ideal.pow_le_pow_right (by lia) (hc1 (n + D) (rem (n + D)) s))
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := a) (M := R) inferInstance hcau
    refine ⟨L, fun n => ?_⟩
    have h1 := SModEq.sub_mem.mp (hL n)
    rwa [smul_eq_mul, Ideal.mul_top] at h1
  choose! L hL using hlim
  have hxL : x - ∑ s ∈ S, L s * s.1.2 = 0 := by
    refine IsHausdorff.haus (I := a) (M := R) inferInstance _ fun n => ?_
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    have h1 : x - ∑ s ∈ S, L s * s.1.2 =
        (rem (n + D)).1 + ∑ s ∈ S, (C (n + D) s - L s) * s.1.2 := by
      rw [hrem]
      simp only [sub_mul, Finset.sum_sub_distrib]
      ring
    rw [h1]
    exact add_mem (Ideal.pow_le_pow_right (Nat.le_add_right n D) (rem (n + D)).2.2)
      (Ideal.sum_mem _ fun s hs => Ideal.mul_mem_right _ _ (hL s hs n))
  rw [sub_eq_zero.mp hxL]
  exact Ideal.sum_mem _ fun s hs => Ideal.mul_mem_left _ _
    (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hs)))

/-- The completion of a Noetherian ring at an ideal is a Noetherian ring. -/
@[book "thm:acmp-noetherian"]
theorem acmp_noetherian (A : Type u) [CommRing A] [IsNoetherianRing A] (I : Ideal A) :
    IsNoetherianRing (AdicCompletion I A) := by
  have hI : I.FG := IsNoetherian.noetherian I
  have h1 := AdicCompletion.isAdicComplete_self I hI
  have h2 : IsNoetherianRing
      (AdicCompletion I A ⧸ I.map (algebraMap A (AdicCompletion I A))) := by
    refine isNoetherianRing_of_ringEquiv (A ⧸ I) (RingEquiv.symm ?_)
    exact (Ideal.quotEquivOfEq (AdicCompletion.ker_evalOneₐ_eq_map I hI).symm).trans
      (RingHom.quotientKerEquivOfSurjective (AdicCompletion.evalOneₐ_surjective I))
  have h3 := isNoetherianRing_reesAlgebra_quotient
    (I := I.map (algebraMap A (AdicCompletion I A))) (hI.map _)
  exact acmp_graded (I.map (algebraMap A (AdicCompletion I A)))

/-- The ring of formal power series in finitely many variables over a Noetherian ring is
Noetherian. In particular this holds over a field, and the ring of `p`-adic integers is
Noetherian. -/
@[book "cor:acmp-power-series"]
theorem acmp_power_series_noetherian :
    (∀ (A : Type u) [CommRing A] [IsNoetherianRing A] (σ : Type v) [Finite σ],
      IsNoetherianRing (MvPowerSeries σ A)) ∧
      (∀ (k : Type u) [Field k] (σ : Type v) [Finite σ], IsNoetherianRing (MvPowerSeries σ k)) ∧
      ∀ (p : ℕ) [Fact p.Prime], IsNoetherianRing ℤ_[p] :=
  ⟨fun _ _ _ _ _ => inferInstance, fun _ _ _ _ => inferInstance, fun _ _ => inferInstance⟩

end Noetherian

/-! ### The intersection theorem -/

section Krull

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/-- The Krull intersection theorem. Let `A` be Noetherian, `M` a finitely generated module and `N`
the intersection of the submodules `I^n M`. (1) `I N = N`, there is an `r ∈ I` with `(1 - r) N = 0`,
and `N` is the set of the `x` with `(1 - a) x = 0` for some `a ∈ I`. (2) If `I` is in the Jacobson
radical, then `N = 0`; this holds if `A` is local and `I ≠ A`. (3) If `A` is a domain and `I ≠ A`,
then the intersection of the powers `I^n` is `0`. -/
@[book "thm:acmp-krull-intersection"]
theorem acmp_krull_intersection (I : Ideal A) (M : Type v) [AddCommGroup M] [Module A M]
    [Module.Finite A M] :
    (I • (⨅ n : ℕ, I ^ n • ⊤ : Submodule A M) = ⨅ n : ℕ, I ^ n • ⊤ ∧
      (∃ r ∈ I, ∀ x ∈ (⨅ n : ℕ, I ^ n • ⊤ : Submodule A M), (1 - r) • x = 0) ∧
      ∀ x, x ∈ (⨅ n : ℕ, I ^ n • ⊤ : Submodule A M) ↔ ∃ a ∈ I, (1 - a) • x = 0) ∧
    ((I ≤ Ring.jacobson A → (⨅ n : ℕ, I ^ n • ⊤ : Submodule A M) = ⊥) ∧
      (IsLocalRing A → I ≠ ⊤ → (⨅ n : ℕ, I ^ n • ⊤ : Submodule A M) = ⊥)) ∧
    (IsDomain A → I ≠ ⊤ → ⨅ n : ℕ, I ^ n = ⊥) := by
  have h1 : I • (⨅ n : ℕ, I ^ n • ⊤ : Submodule A M) = ⨅ n : ℕ, I ^ n • ⊤ := by
    refine le_antisymm Submodule.smul_le_right fun x hx => ?_
    obtain ⟨r, hr⟩ := (I.mem_iInf_smul_pow_eq_bot_iff x).mp hx
    rw [← hr]
    exact Submodule.smul_mem_smul r.2 hx
  refine ⟨⟨h1, ?_, fun x => ?_⟩, ⟨I.iInf_pow_smul_eq_bot_of_le_jacobson,
    fun _ => I.iInf_pow_smul_eq_bot_of_isLocalRing⟩, fun _ => I.iInf_pow_eq_bot_of_isDomain⟩
  · obtain ⟨r, hr, hr'⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I
      (⨅ n : ℕ, I ^ n • ⊤ : Submodule A M) (IsNoetherian.noetherian _) h1.ge
    exact ⟨r, hr, fun x hx => by rw [sub_smul, one_smul, hr' x hx, sub_self]⟩
  · rw [I.mem_iInf_smul_pow_eq_bot_iff x]
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨r, r.2, by rw [sub_smul, one_smul, hr, sub_self]⟩
    · rintro ⟨r, hr, h⟩
      rw [sub_smul, one_smul, sub_eq_zero] at h
      exact ⟨⟨r, hr⟩, h.symm⟩

variable [IsLocalRing A]

open IsLocalRing in
/-- An element of a finitely generated module over a Noetherian local ring is in the submodule `N`
if it is in `N + m^n M` for each `n`. -/
theorem acmp_embeds_aux {M : Type v} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (N : Submodule A M) (x : M) (hx : ∀ n : ℕ, x ∈ N ⊔ maximalIdeal A ^ n • ⊤) : x ∈ N := by
  rw [← Submodule.Quotient.mk_eq_zero N, ← Submodule.mem_bot A,
    ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := M ⧸ N) (maximalIdeal A)
      (maximalIdeal.isMaximal A).ne_top, Submodule.mem_iInf]
  intro n
  have h1 := Submodule.mem_map_of_mem (f := N.mkQ) (hx n)
  rwa [Submodule.map_sup, Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ,
    Submodule.mkQ_map_self, bot_sup_eq] at h1

open IsLocalRing in
/-- Let `A` be a Noetherian local ring with maximal ideal `m`, and take completions at `m`. (1) For
a finitely generated module `M` the map `M → M̂` is injective; so `A → Â` is injective. (2) Each
submodule `N` of `M` is closed: it is the intersection of the submodules `N + m^n M`. (3) For each
ideal `J` of `A`, `J Â ∩ A = J`. -/
@[book "cor:acmp-embeds"]
theorem acmp_embeds :
    ((∀ (M : Type v) [AddCommGroup M] [Module A M] [Module.Finite A M],
        Function.Injective (AdicCompletion.of (maximalIdeal A) M)) ∧
      Function.Injective (algebraMap A (AdicCompletion (maximalIdeal A) A))) ∧
    (∀ (M : Type v) [AddCommGroup M] [Module A M] [Module.Finite A M] (N : Submodule A M),
      ⨅ n : ℕ, N ⊔ maximalIdeal A ^ n • ⊤ = N) ∧
    ∀ J : Ideal A, (J.map (algebraMap A (AdicCompletion (maximalIdeal A) A))).under A = J := by
  refine ⟨⟨fun M _ _ _ => AdicCompletion.of_injective _ M, AdicCompletion.of_injective _ A⟩,
    fun M _ _ _ N => ?_, fun J => ?_⟩
  · refine le_antisymm (fun x hx => ?_) (le_iInf fun n => le_sup_left)
    exact acmp_embeds_aux N x fun n => (Submodule.mem_iInf _).mp hx n
  · refine le_antisymm (fun x hx => ?_) Ideal.le_comap_map
    refine acmp_embeds_aux J x fun n => ?_
    have h1 := Ideal.mem_map_of_mem (AdicCompletion.evalₐ (maximalIdeal A) n).toRingHom
      (Ideal.mem_comap.mp hx)
    rw [Ideal.map_map] at h1
    have h2 : (AdicCompletion.evalₐ (maximalIdeal A) n).toRingHom.comp
        (algebraMap A (AdicCompletion (maximalIdeal A) A)) =
          Ideal.Quotient.mk (maximalIdeal A ^ n) :=
      RingHom.ext fun y => AdicCompletion.evalₐ_of _ n y
    rw [h2] at h1
    have h3 : Ideal.Quotient.mk (maximalIdeal A ^ n) x ∈
        J.map (Ideal.Quotient.mk (maximalIdeal A ^ n)) := by
      rw [← h2]
      rw [← h2] at h1
      exact h1
    rw [smul_eq_mul, Ideal.mul_top]
    exact Ideal.mem_quotient_iff_mem_sup.mp h3

end Krull

/-! ### Hensel's lemma -/

section Hensel

variable {A : Type u} [CommRing A]

open IsLocalRing

/-- Newton's method modulo `m^n`: a simple root of `f` modulo `m` lifts to a root modulo `m^n`, and
two lifts agree modulo `m^n`. -/
theorem acmp_newton [IsLocalRing A] (f : A[X]) (a : A) (h : f.eval a ∈ maximalIdeal A)
    (h' : f.derivative.eval a ∉ maximalIdeal A) (n : ℕ) :
    (∃ b, a - b ∈ maximalIdeal A ∧ f.eval b ∈ maximalIdeal A ^ n) ∧
      ∀ b b', a - b ∈ maximalIdeal A → f.eval b ∈ maximalIdeal A ^ n →
        a - b' ∈ maximalIdeal A → f.eval b' ∈ maximalIdeal A ^ n →
          b - b' ∈ maximalIdeal A ^ n := by
  have hnil : ∀ x ∈ maximalIdeal A, IsNilpotent (Ideal.Quotient.mk (maximalIdeal A ^ n) x) :=
    fun x hx => ⟨n, by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hx n)⟩
  have hev : ∀ (g : A[X]) (x : A), aeval (Ideal.Quotient.mk (maximalIdeal A ^ n) x) g =
      Ideal.Quotient.mk (maximalIdeal A ^ n) (g.eval x) :=
    fun g x => aeval_algebraMap_apply_eq_algebraMap_eval x g
  have h1 : IsNilpotent (aeval (Ideal.Quotient.mk (maximalIdeal A ^ n) a) f) := by
    rw [hev]
    exact hnil _ h
  have h2 : IsUnit (aeval (Ideal.Quotient.mk (maximalIdeal A ^ n) a) f.derivative) := by
    rw [hev]
    exact (notMem_maximalIdeal.mp h').map _
  obtain ⟨r, ⟨hr1, hr2⟩, hr3⟩ := existsUnique_nilpotent_sub_and_aeval_eq_zero h1 h2
  have huniq : ∀ b, a - b ∈ maximalIdeal A → f.eval b ∈ maximalIdeal A ^ n →
      Ideal.Quotient.mk (maximalIdeal A ^ n) b = r := fun b hb hb' => hr3 _ ⟨by
    rw [← map_sub]
    exact hnil _ hb, by
    rw [hev]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hb'⟩
  refine ⟨?_, fun b b' hb hfb hb' hfb' =>
    Ideal.Quotient.eq.mp ((huniq b hb hfb).trans (huniq b' hb' hfb').symm)⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨a, by simp, by simp⟩
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [hev] at hr2
    refine ⟨b, ?_, Ideal.Quotient.eq_zero_iff_mem.mp hr2⟩
    obtain ⟨k, hk⟩ := hr1
    rw [← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hk
    exact (maximalIdeal.isMaximal A).isPrime.mem_of_pow_mem k
      (Ideal.pow_le_self hn.ne' hk)

/-- Hensel's lemma. Let `A` be a complete local ring with maximal ideal `m`, let `f` be a polynomial
over `A`, and let `a ∈ A` with `f(a) ∈ m` and `f'(a) ∉ m`. Then there is exactly one `b ∈ A` with
`f(b) = 0` and `b ≡ a` modulo `m`. -/
@[book "prop:acmp-hensel"]
theorem acmp_hensel [AcmpCompleteLocalRing A] (f : A[X]) (a : A)
    (h : f.eval a ∈ maximalIdeal A) (h' : f.derivative.eval a ∉ maximalIdeal A) :
    ∃! b, f.eval b = 0 ∧ b - a ∈ maximalIdeal A := by
  have hcomp : IsAdicComplete (maximalIdeal A) A := AcmpCompleteLocalRing.complete
  have hzero : ∀ x : A, (∀ n : ℕ, x ∈ maximalIdeal A ^ n) → x = 0 := fun x hx =>
    IsHausdorff.haus (I := maximalIdeal A) (M := A) inferInstance x fun n => by
      rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
      exact hx n
  choose s hs1 hs2 using fun n => (acmp_newton f a h h' n).1
  have hcau : AdicCompletion.IsAdicCauchy (maximalIdeal A) A s := by
    rw [AdicCompletion.isAdicCauchy_iff]
    intro n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    exact (acmp_newton f a h h' n).2 _ _ (hs1 n) (hs2 n) (hs1 (n + 1))
      (Ideal.pow_le_pow_right n.le_succ (hs2 (n + 1)))
  obtain ⟨b, hb⟩ := IsPrecomplete.prec (I := maximalIdeal A) (M := A) inferInstance hcau
  have hb' : ∀ n, s n - b ∈ maximalIdeal A ^ n := fun n => by
    have h1 := SModEq.sub_mem.mp (hb n)
    rwa [smul_eq_mul, Ideal.mul_top] at h1
  refine ⟨b, ⟨hzero _ fun n => ?_, ?_⟩, fun b' hb0 => ?_⟩
  · have h1 : f.eval (s n) - f.eval b ∈ maximalIdeal A ^ n :=
      Ideal.mem_of_dvd _ (sub_dvd_eval_sub (s n) b f) (hb' n)
    simpa using sub_mem (hs2 n) h1
  · have h1 := hb' 1
    rw [pow_one] at h1
    have h2 := neg_mem (add_mem (hs1 1) h1)
    rwa [sub_add_sub_cancel, neg_sub] at h2
  · refine sub_eq_zero.mp (hzero _ fun n => (acmp_newton f a h h' n).2 _ _ ?_ ?_ ?_ ?_)
    · rw [← neg_sub]
      exact neg_mem hb0.2
    · rw [hb0.1]
      exact zero_mem _
    · have h1 := hb' 1
      rw [pow_one] at h1
      simpa using add_mem (hs1 1) h1
    · have h1 : f.eval (s n) - f.eval b ∈ maximalIdeal A ^ n :=
        Ideal.mem_of_dvd _ (sub_dvd_eval_sub (s n) b f) (hb' n)
      simpa using sub_mem (hs2 n) h1

end Hensel

end Math3.A7
