/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.PrincipalIdealDomain
import Math3.A4.Ch01RingsIdeals

/-!
# A4 Chapter 2: Quotient Rings

The statements of Chapter 2 of A4 Rings. The quotient ring `R/I` of the book is `R ⧸ I` of
Mathlib, and the quotient map `a ↦ a + I` is `Ideal.Quotient.mk I`. Most results are stated
for a commutative ring, where an ideal of the book is `Ideal R` of Mathlib. The ring
`F[x]/(f)` of the book, with the class `α` of `x`, is `AdjoinRoot f` with `AdjoinRoot.root f`.
-/

universe u

namespace Math3.A4

open Polynomial

/-- The product `(a + I)(b + I) = ab + I` is well defined for an additive subgroup `I`
exactly when `I` is a two-sided ideal: `ra ∈ I` and `ar ∈ I` for all `r` and all `a ∈ I`. -/
@[book "prop:rquo-well-defined"]
theorem product_well_defined {R : Type*} [Ring R] (I : AddSubgroup R) :
    (∀ a a' b b' : R, a - a' ∈ I → b - b' ∈ I → a * b - a' * b' ∈ I) ↔
      ∀ r : R, ∀ x ∈ I, r * x ∈ I ∧ x * r ∈ I := by
  constructor
  · intro h r x hx
    refine ⟨?_, ?_⟩
    · simpa using h r r x 0 (by simp [I.zero_mem]) (by simpa using hx)
    · simpa using h x 0 r r (by simpa using hx) (by simp [I.zero_mem])
  · intro h a a' b b' ha hb
    have e : a * b - a' * b' = a * (b - b') + (a - a') * b' := by
      simp only [mul_sub, sub_mul]
      abel
    rw [e]
    exact I.add_mem (h a _ hb).1 (h b' _ ha).2

section Comm

variable {A S : Type*} [CommRing A] [CommRing S]

/-- The quotient ring `A/I`: the cosets `a + I` with the sum and the product of classes. -/
@[book "def:rquo-quotient-ring"]
abbrev QuotientRing (I : Ideal A) : Type _ :=
  A ⧸ I

/-- The quotient map `π : A → A/I`, `π(a) = a + I`. -/
@[book "def:rquo-quotient-ring"]
abbrev quotientMap (I : Ideal A) : A →+* QuotientRing I :=
  Ideal.Quotient.mk I

/-- Two elements have the same class exactly when their difference lies in `I`. -/
theorem quotientMap_eq_iff (I : Ideal A) (a b : A) :
    quotientMap I a = quotientMap I b ↔ a - b ∈ I :=
  Ideal.Quotient.eq

/-- A subset of `A` is an ideal exactly when it is the kernel of a ring homomorphism from
`A`.

Partial: The statement is proved for a commutative ring, where an ideal is an `Ideal` of Mathlib.
The case of a ring that is not commutative, with two-sided ideals, is left out. -/
@[book "prop:rquo-ideals-kernels"]
theorem isIdeal_iff_kernel {A : Type u} [CommRing A] (I : Set A) :
    IsIdeal I ↔ ∃ (T : Type u) (_ : CommRing T) (φ : A →+* T), ker φ = I := by
  constructor
  · intro h
    obtain ⟨J, rfl⟩ := (isIdeal_iff I).mp h
    refine ⟨A ⧸ J, inferInstance, Ideal.Quotient.mk J, ?_⟩
    rw [ker_eq, Ideal.mk_ker]
  · rintro ⟨T, _, φ, rfl⟩
    exact ker_isIdeal φ

/-- The universal property of the quotient: a ring homomorphism `φ` with `I ⊆ ker φ` comes
from exactly one ring homomorphism `A/I → S` with `a + I ↦ φ(a)`. -/
@[book "prop:rquo-universal"]
theorem quotient_universal (I : Ideal A) (φ : A →+* S) (h : I ≤ RingHom.ker φ) :
    ∃! ψ : A ⧸ I →+* S, ∀ a : A, ψ (Ideal.Quotient.mk I a) = φ a := by
  have h' : ∀ a ∈ I, φ a = 0 := fun a ha => h ha
  refine ⟨Ideal.Quotient.lift I φ h', fun a => Ideal.Quotient.lift_mk I φ h', fun ψ hψ => ?_⟩
  apply Ideal.Quotient.ringHom_ext
  ext a
  simp only [RingHom.comp_apply]
  rw [hψ a, Ideal.Quotient.lift_mk]

/-- The first isomorphism theorem: `ker φ` is an ideal, the image is a subring, and
`a + ker φ ↦ φ(a)` is a ring isomorphism `A/ker φ ≅ φ(A)`. -/
@[book "thm:rquo-first-isomorphism"]
theorem first_isomorphism (φ : A →+* S) :
    IsIdeal (ker φ) ∧ IsSubring (Set.range φ) ∧
      ∃ e : A ⧸ RingHom.ker φ ≃+* φ.range,
        ∀ a : A, (e (Ideal.Quotient.mk _ a) : S) = φ a :=
  ⟨ker_isIdeal φ, ⟨φ.range, RingHom.coe_range φ⟩, RingHom.quotientKerEquivRange φ,
    fun _ => rfl⟩

/-- The preimage of an ideal is an ideal that contains the kernel, and the image of an ideal
under an onto homomorphism is an ideal. -/
@[book "prop:rquo-image-preimage"]
theorem image_preimage (φ : A →+* S) :
    (∀ J : Ideal S, IsIdeal (φ ⁻¹' (J : Set S)) ∧ ker φ ⊆ φ ⁻¹' (J : Set S)) ∧
      (Function.Surjective φ → ∀ I : Ideal A, IsIdeal (φ '' (I : Set A))) := by
  refine ⟨fun J => ⟨(isIdeal_iff _).mpr ⟨J.comap φ, rfl⟩, fun a ha => ?_⟩,
    fun hφ I => (isIdeal_iff _).mpr ⟨I.map φ, ?_⟩⟩
  · change φ a ∈ J
    rw [show φ a = 0 from ha]
    exact J.zero_mem
  · ext y
    rw [SetLike.mem_coe, Ideal.mem_map_iff_of_surjective φ hφ]
    rfl

/-- The correspondence theorem: `J ↦ J/I` is a bijection from the ideals that contain `I` to
the ideals of `A/I`, with inverse `K ↦ π⁻¹(K)`, and it keeps inclusion. -/
@[book "thm:rquo-correspondence"]
theorem correspondence (I : Ideal A) :
    (∀ J : Ideal A, I ≤ J → (J.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = J) ∧
      (∀ K : Ideal (A ⧸ I), (K.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I) = K) ∧
      (∀ J₁ J₂ : Ideal A, I ≤ J₁ → I ≤ J₂ →
        (J₁ ≤ J₂ ↔ J₁.map (Ideal.Quotient.mk I) ≤ J₂.map (Ideal.Quotient.mk I))) := by
  have hc : ∀ J : Ideal A, I ≤ J →
      (J.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = J := by
    intro J hJ
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.mpr hJ]
  refine ⟨hc, fun K => Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective K,
    fun J₁ J₂ h₁ h₂ => ⟨Ideal.map_mono, fun h => ?_⟩⟩
  rw [← hc J₁ h₁, ← hc J₂ h₂]
  exact Ideal.comap_mono h

/-- The third isomorphism theorem: for `I ⊆ J`, `(A/I)/(J/I) ≅ A/J` by
`(a + I) + J/I ↦ a + J`. -/
@[book "prop:rquo-third-isomorphism"]
theorem third_isomorphism (I J : Ideal A) (h : I ≤ J) :
    ∃ e : (A ⧸ I) ⧸ J.map (Ideal.Quotient.mk I) ≃+* A ⧸ J,
      ∀ a : A, e (Ideal.Quotient.mk _ (Ideal.Quotient.mk I a)) = Ideal.Quotient.mk J a :=
  ⟨DoubleQuot.quotQuotEquivQuotOfLE h, fun a => DoubleQuot.quotQuotEquivQuotOfLE_quotQuotMk a h⟩

/-- The set `S + I` of a subring and an ideal is a subring. -/
theorem isSubring_add (T : Subring A) (I : Ideal A) :
    IsSubring {x | ∃ s ∈ T, ∃ a ∈ I, x = s + a} := by
  rw [isSubring_iff]
  refine ⟨⟨1, T.one_mem, 0, I.zero_mem, (add_zero 1).symm⟩, ?_, ?_⟩
  · rintro _ ⟨s, hs, a, ha, rfl⟩ _ ⟨t, ht, b, hb, rfl⟩
    exact ⟨s - t, T.sub_mem hs ht, a - b, I.sub_mem ha hb, by ring⟩
  · rintro _ ⟨s, hs, a, ha, rfl⟩ _ ⟨t, ht, b, hb, rfl⟩
    refine ⟨s * t, T.mul_mem hs ht, s * b + a * t + a * b, ?_, by ring⟩
    exact I.add_mem (I.add_mem (I.mul_mem_left s hb) (I.mul_mem_right t ha))
      (I.mul_mem_left a hb)

/-- The second isomorphism theorem: `S + I` is a subring, `S ∩ I` is an ideal of `S`, and
`S/(S ∩ I) ≅ (S + I)/I` by `s + S ∩ I ↦ s + I`. -/
@[book "prop:rquo-second-isomorphism"]
theorem second_isomorphism (T : Subring A) (I : Ideal A) :
    ∃ U : Subring A, (U : Set A) = {x | ∃ s ∈ T, ∃ a ∈ I, x = s + a} ∧
      ∃ hTU : T ≤ U, ∃ e : T ⧸ I.comap T.subtype ≃+* U ⧸ I.comap U.subtype,
        ∀ s : T, e (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (Subring.inclusion hTU s) := by
  obtain ⟨U, hU⟩ := isSubring_add T I
  have hTU : T ≤ U := fun s hs => by
    rw [← SetLike.mem_coe, hU]
    exact ⟨s, hs, 0, I.zero_mem, (add_zero s).symm⟩
  let f : T →+* U ⧸ I.comap U.subtype :=
    (Ideal.Quotient.mk (I.comap U.subtype)).comp (Subring.inclusion hTU)
  have hsurj : Function.Surjective f := by
    rintro ⟨u⟩
    have hu : (u : A) ∈ (U : Set A) := u.2
    rw [hU] at hu
    obtain ⟨s, hs, a, ha, hsa⟩ := hu
    refine ⟨⟨s, hs⟩, ?_⟩
    change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ u
    rw [Ideal.Quotient.eq, Ideal.mem_comap]
    change (s : A) - u ∈ I
    rw [hsa]
    simpa using I.neg_mem ha
  have hker : RingHom.ker f = I.comap T.subtype := by
    ext s
    rw [RingHom.mem_ker, Ideal.mem_comap]
    change Ideal.Quotient.mk _ _ = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_comap]
    rfl
  refine ⟨U, hU, hTU, (Ideal.quotEquivOfEq hker.symm).trans
    (RingHom.quotientKerEquivOfSurjective hsurj), fun s => rfl⟩

/-- An ideal `P` is prime when `P ≠ A` and `ab ∈ P` gives `a ∈ P` or `b ∈ P`. -/
@[book "def:rquo-prime-ideal"]
def IsPrimeIdeal (P : Ideal A) : Prop :=
  P ≠ ⊤ ∧ ∀ a b : A, a * b ∈ P → a ∈ P ∨ b ∈ P

/-- A prime ideal of the book is `Ideal.IsPrime` of Mathlib. -/
theorem isPrimeIdeal_iff (P : Ideal A) : IsPrimeIdeal P ↔ P.IsPrime :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, fun {a b} h => h2 a b h⟩, fun h => ⟨h.ne_top, fun _ _ => h.mem_or_mem⟩⟩

/-- An ideal `M` is maximal when `M ≠ A` and the only ideals `J ⊇ M` are `M` and `A`. -/
@[book "def:rquo-maximal-ideal"]
def IsMaximalIdeal (M : Ideal A) : Prop :=
  M ≠ ⊤ ∧ ∀ J : Ideal A, M ≤ J → J = M ∨ J = ⊤

/-- A maximal ideal of the book is `Ideal.IsMaximal` of Mathlib. -/
theorem isMaximalIdeal_iff (M : Ideal A) : IsMaximalIdeal M ↔ M.IsMaximal := by
  rw [Ideal.isMaximal_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun J hJ => ?_⟩
    rcases h2 J hJ.le with h | h
    · exact absurd h hJ.ne'
    · exact h
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun J hJ => ?_⟩
    rcases eq_or_lt_of_le hJ with h | h
    · exact Or.inl h.symm
    · exact Or.inr (h2 J h)

/-- An ideal `I` is prime exactly when `A/I` is a domain, and maximal exactly when `A/I` is a
field. -/
@[book "thm:rquo-prime-maximal"]
theorem prime_maximal_quotient (I : Ideal A) :
    (I.IsPrime ↔ IsDomain (A ⧸ I)) ∧ (I.IsMaximal ↔ IsField (A ⧸ I)) :=
  ⟨Ideal.Quotient.isDomain_iff_prime I |>.symm,
    Ideal.Quotient.maximal_ideal_iff_isField_quotient I⟩

/-- In a commutative ring every maximal ideal is prime. -/
@[book "prop:rquo-maximal-is-prime"]
theorem maximal_isPrime (M : Ideal A) (h : M.IsMaximal) : M.IsPrime :=
  h.isPrime

/-- An ideal `I ≠ A` lies in a maximal ideal. -/
@[book "prop:rquo-maximal-exists"]
theorem exists_maximal_le (I : Ideal A) (hI : I ≠ ⊤) : ∃ M : Ideal A, M.IsMaximal ∧ I ≤ M :=
  Ideal.exists_le_maximal I hI

/-- A commutative ring with `1 ≠ 0` has a maximal ideal, and a non-unit lies in a maximal
ideal. -/
@[book "cor:rquo-nonunit-maximal"]
theorem nonunit_maximal [Nontrivial A] :
    (∃ M : Ideal A, M.IsMaximal) ∧ ∀ a : A, ¬IsUnit a → ∃ M : Ideal A, M.IsMaximal ∧ a ∈ M :=
  ⟨Ideal.exists_maximal A, fun _ ha => exists_max_ideal_of_mem_nonunits ha⟩

end Comm

/-- For `n ≥ 2`, `ℤ/n` is a field exactly when it is a domain, exactly when `n` is prime. -/
@[book "cor:rquo-zn-field"]
theorem zmod_field_iff {n : ℕ} (hn : 2 ≤ n) :
    (IsField (ZMod n) ↔ IsDomain (ZMod n)) ∧ (IsDomain (ZMod n) ↔ n.Prime) := by
  have : NeZero n := ⟨by omega⟩
  have hfin : IsDomain (ZMod n) → IsField (ZMod n) := fun _ => Finite.isDomain_to_isField _
  have hdom : IsDomain (ZMod n) ↔ n.Prime := by
    constructor
    · intro _
      have h := CharP.char_is_prime_or_zero (ZMod n) n
      exact h.resolve_right (NeZero.ne n)
    · intro hp
      have : Fact n.Prime := ⟨hp⟩
      infer_instance
  exact ⟨⟨fun h => h.isDomain, hfin⟩, hdom⟩

section Poly

variable {F : Type*} [Field F]

/-- For `f` of degree `n ≥ 1` over a field, these are equivalent: `f` is irreducible, `(f)` is
maximal, `F[x]/(f)` is a field, and `F[x]/(f)` is a domain. -/
@[book "prop:rquo-irreducible-maximal"]
theorem irreducible_tfae (f : F[X]) (hf : 1 ≤ f.natDegree) :
    List.TFAE [Irreducible f, (Ideal.span {f}).IsMaximal, IsField (F[X] ⧸ Ideal.span {f}),
      IsDomain (F[X] ⧸ Ideal.span {f})] := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  tfae_have 1 → 2 := fun h => PrincipalIdealRing.isMaximal_of_irreducible h
  tfae_have 2 ↔ 3 := Ideal.Quotient.maximal_ideal_iff_isField_quotient _
  tfae_have 2 → 4 := fun h => (Ideal.Quotient.isDomain_iff_prime _).mpr h.isPrime
  tfae_have 4 → 1 := fun h =>
    ((Ideal.span_singleton_prime hf0).mp ((Ideal.Quotient.isDomain_iff_prime _).mp h)).irreducible
  tfae_finish

/-- For `f` irreducible of degree `n`, the ring `K = F[x]/(f)` is a field, `a ↦ a + (f)` is a
one to one ring homomorphism `F → K`, the class `α` of `x` is a root of `f`, and
`1, α, ..., α^(n-1)` is a basis of `K` over `F`, so `[K : F] = n`. -/
@[book "thm:rquo-adjoin-root"]
theorem adjoin_root (f : F[X]) [Fact (Irreducible f)] :
    IsField (AdjoinRoot f) ∧ Function.Injective (AdjoinRoot.of f) ∧
      f.eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) = 0 ∧
      (AdjoinRoot.powerBasis (Fact.out : Irreducible f).ne_zero).gen = AdjoinRoot.root f ∧
      (AdjoinRoot.powerBasis (Fact.out : Irreducible f).ne_zero).dim = f.natDegree ∧
      Module.finrank F (AdjoinRoot f) = f.natDegree :=
  ⟨Field.toIsField _, (AdjoinRoot.of f).injective, AdjoinRoot.eval₂_root f, rfl, rfl,
    (AdjoinRoot.powerBasis (Fact.out : Irreducible f).ne_zero).finrank⟩

/-- A polynomial of degree at least `1` over `F` has a root in some field that contains `F`. -/
@[book "cor:rquo-root-exists"]
theorem root_exists {F : Type u} [Field F] (g : F[X]) (hg : 1 ≤ g.natDegree) :
    ∃ (K : Type u) (_ : Field K) (i : F →+* K),
      Function.Injective i ∧ ∃ α : K, g.eval₂ i α = 0 := by
  have hdeg : g.degree ≠ 0 := (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_eval₂_eq_zero (algebraMap F (AlgebraicClosure F)) g hdeg
  exact ⟨AlgebraicClosure F, inferInstance, algebraMap F _, (algebraMap F _).injective, α, hα⟩

end Poly

end Math3.A4
