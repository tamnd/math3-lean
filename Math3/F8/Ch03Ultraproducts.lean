/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.ModelTheory.Algebra.Field.Basic
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Math3.F2.Ch08Compactness

/-!
# F8 Chapter 3: ultraproducts, first results

This module ties Sections 3.1 and 3.2 of the volume F8.

* Nonprincipal ultrafilters, and one that contains a given infinite set.
* The ultraproduct of the prime fields, and the sentence "`-1` is a square".
* Ultrapowers, the diagonal map, and reducts of ultraproducts.
* Ultraproducts of sets and of functions.

The ultraproduct is the type `LskUltraproduct U M` of the volume F2, which is `Filter.Product` of
Mathlib. The class of a function `a` is `ulprMk U a`. An ultrafilter on the index set `I` is a
Mathlib `Ultrafilter I`, and "for `U`-almost all `i`" is `∀ᶠ i in U`.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Ring FirstOrder.Field Math3.F2

universe u v u' v' w w' w''

/-! ### Classes of functions -/

section Classes

variable {I : Type w} {U : Ultrafilter I} {M : I → Type w'}

/-- The class of a function in an ultraproduct. -/
abbrev ulprMk (U : Ultrafilter I) (a : ∀ i, M i) : LskUltraproduct U M :=
  (a : (U : Filter I).Product M)

/-- The tuple of the classes of a tuple of functions. -/
abbrev ulprTuple (U : Ultrafilter I) {κ : Type*} (b : κ → ∀ i, M i) : κ → LskUltraproduct U M :=
  fun j => ulprMk U (b j)

/-- Two functions have the same class when they agree at almost all indices. -/
theorem ulpr_mk_eq {a b : ∀ i, M i} :
    ulprMk U a = ulprMk U b ↔ ∀ᶠ i in (U : Filter I), a i = b i :=
  Quotient.eq''

/-- Each element of an ultraproduct is a class. -/
theorem ulpr_exists_rep (x : LskUltraproduct U M) : ∃ a : ∀ i, M i, ulprMk U a = x :=
  Quotient.exists_rep x

/-- Each tuple of elements of an ultraproduct is a tuple of classes. -/
theorem ulpr_exists_tuple {κ : Type*} (x : κ → LskUltraproduct U M) :
    ∃ b : κ → ∀ i, M i, ulprTuple U b = x := by
  choose b hb using fun j => ulpr_exists_rep (x j)
  exact ⟨b, funext hb⟩

/-- Two finite tuples of functions have the same classes when they agree at almost all indices. -/
theorem ulpr_tuple_eq {κ : Type*} [Finite κ] {b b' : κ → ∀ i, M i} :
    ulprTuple U b = ulprTuple U b' ↔
      ∀ᶠ i in (U : Filter I), (fun j => b j i) = fun j => b' j i := by
  constructor
  · intro h
    have h1 : ∀ᶠ i in (U : Filter I), ∀ j, b j i = b' j i :=
      Filter.eventually_all.2 fun j => ulpr_mk_eq.1 (congrFun h j)
    exact h1.mono fun i hi => funext hi
  · intro h
    exact funext fun j => ulpr_mk_eq.2 (h.mono fun i hi => congrFun hi j)

variable {L : Language.{u, v}} [∀ i, L.Structure (M i)]

/-- The meaning of a relation symbol in an ultraproduct. -/
theorem ulpr_relMap {n : ℕ} (R : L.Relations n) (b : Fin n → ∀ i, M i) :
    Structure.RelMap R (ulprTuple U b) ↔
      ∀ᶠ i in (U : Filter I), Structure.RelMap R fun j => b j i := by
  apply relMap_quotient_mk'

/-- An ultraproduct of models of `T` is a model of `T`. -/
theorem ulpr_model [∀ i, Nonempty (M i)] {T : L.Theory}
    (h : ∀ᶠ i in (U : Filter I), M i ⊨ T) : LskUltraproduct U M ⊨ T :=
  (Theory.model_iff T).2 fun σ hσ => (Ultraproduct.sentence_realize σ).2
    (h.mono fun _ hi => (Theory.model_iff T).1 hi σ hσ)

end Classes

/-! ### Nonprincipal ultrafilters -/

section Nonprincipal

variable {I : Type w}

/-- An ultrafilter is nonprincipal when it is not the ultrafilter of the sets that contain one
given point. -/
def UlprIsNonprincipal (U : Ultrafilter I) : Prop :=
  ∀ i, U ≠ pure i

/-- An ultrafilter is nonprincipal exactly when it contains each set with a finite complement. -/
theorem ulpr_nonprincipal_iff {U : Ultrafilter I} :
    UlprIsNonprincipal U ↔ (U : Filter I) ≤ Filter.cofinite := by
  refine ⟨fun h => U.le_cofinite_or_eq_pure.resolve_right fun ⟨i, hi⟩ => h i hi, fun h i hi => ?_⟩
  have h1 : ({i}ᶜ : Set I) ∈ (U : Filter I) := h (Set.finite_singleton i).compl_mem_cofinite
  rw [hi, Ultrafilter.coe_pure, Filter.mem_pure] at h1
  exact h1 rfl

/-- Each infinite set belongs to a nonprincipal ultrafilter. -/
theorem ulpr_exists_nonprincipal {S : Set I} (hS : S.Infinite) :
    ∃ U : Ultrafilter I, UlprIsNonprincipal U ∧ S ∈ U := by
  have h : (Filter.cofinite ⊓ Filter.principal S).NeBot :=
    Filter.cofinite_inf_principal_neBot_iff.2 hS
  have hle := Ultrafilter.of_le (Filter.cofinite ⊓ Filter.principal S)
  exact ⟨Ultrafilter.of (Filter.cofinite ⊓ Filter.principal S),
    ulpr_nonprincipal_iff.2 (hle.trans inf_le_left),
    (hle.trans inf_le_right) (Filter.mem_principal_self S)⟩

end Nonprincipal

/-! ### The ultraproduct of the prime fields -/

section PrimeFields

/-- A member of the type of the primes is a prime. -/
instance ulprFactPrime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- The field with `p` elements as a structure for the language of rings. -/
instance ulprPrimeRing (p : Nat.Primes) : CompatibleRing (ZMod (p : ℕ)) :=
  compatibleRingOfRing (ZMod (p : ℕ))

/-- The structure `K = ∏ F_p / U`, the ultraproduct of the prime fields over an ultrafilter on
the set of the primes. -/
abbrev UlprPrimeField (U : Ultrafilter Nat.Primes) : Type :=
  LskUltraproduct U fun p : Nat.Primes => ZMod (p : ℕ)

/-- The ultraproduct of the prime fields satisfies the axioms of fields. -/
theorem ulpr_primeField_model (U : Ultrafilter Nat.Primes) :
    UlprPrimeField U ⊨ Theory.field :=
  ulpr_model (Filter.Eventually.of_forall fun p =>
    (inferInstance : Theory.field.Model (ZMod (p : ℕ))))

/-- The field operations of `K`, read from its structure for the language of rings. -/
noncomputable instance ulprPrimeFieldField (U : Ultrafilter Nat.Primes) :
    Field (UlprPrimeField U) :=
  have := ulpr_primeField_model U
  fieldOfModelField (UlprPrimeField U)

/-- The sentence "`-1` is a square". -/
def ulprSquare : Language.ring.Sentence :=
  ∃' ((-(1 : Language.ring.Term _)) =' (&0 * &0))

/-- The meaning of the sentence "`-1` is a square". -/
theorem ulpr_realize_square {R : Type*} [Add R] [Mul R] [Neg R] [Zero R] [One R]
    [CompatibleRing R] : R ⊨ ulprSquare ↔ IsSquare (-1 : R) := by
  simp [ulprSquare, Sentence.Realize, Formula.Realize, Fin.snoc, IsSquare]

/-- The theorem of Łoś for the sentence "`-1` is a square". -/
theorem ulpr_square_iff (U : Ultrafilter Nat.Primes) :
    IsSquare (-1 : UlprPrimeField U) ↔
      ∀ᶠ p : Nat.Primes in U, IsSquare (-1 : ZMod (p : ℕ)) := by
  have h : (UlprPrimeField U) ⊨ ulprSquare ↔ ∀ᶠ p : Nat.Primes in U,
      ZMod (p : ℕ) ⊨ ulprSquare := Ultraproduct.sentence_realize ulprSquare
  have := ulpr_primeField_model U
  let _ : CompatibleRing (UlprPrimeField U) := compatibleRingOfModelField (UlprPrimeField U)
  exact ulpr_realize_square.symm.trans (h.trans (Filter.eventually_congr
    (Filter.Eventually.of_forall fun p => ulpr_realize_square)))

/-- The primes `p = 2` and `p = 4 k + 1`. -/
def ulprSquarePrimes : Set Nat.Primes :=
  {p | (p : ℕ) = 2 ∨ ∃ k : ℕ, (p : ℕ) = 4 * k + 1}

/-- A set of primes that contains each prime with a given residue modulo 4, prime to 4, is
infinite. -/
theorem ulpr_infinite_primes {r : ℕ} (hr : r.Coprime 4) {S : Set Nat.Primes}
    (h : ∀ p : Nat.Primes, (p : ℕ) % 4 = r % 4 → p ∈ S) : S.Infinite := by
  intro hfin
  obtain ⟨n, hn⟩ := (hfin.image fun p : Nat.Primes => (p : ℕ)).bddAbove
  obtain ⟨p, hp, hpp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq n (q := 4) (a := r) (by decide) hr
  exact absurd (hn (Set.mem_image_of_mem (fun p : Nat.Primes => (p : ℕ)) (h ⟨p, hpp⟩ hmod)))
    (not_le.2 hp)

/-- **Proposition (The square root of `-1`).**

1. `-1` is a square in `F_p` if and only if `p = 2` or `p` has the form `4k + 1`.
2. The set `S` of these primes and its complement in `P` are infinite.
3. There are nonprincipal ultrafilters `U` and `V` on `P` such that `-1` is a square in
   `∏ F_p / U` and is not a square in `∏ F_p / V`.

In Lean: `P` is the type `Nat.Primes`, the set `S` is `ulprSquarePrimes`, and the ultraproduct
`UlprPrimeField U` is a field through the axioms of fields and the theorem of Łoś. Part 2 uses
the theorem of Dirichlet on primes in arithmetic progressions. -/
@[book "prop:ulpr-minus-one"]
theorem ulpr_minus_one :
    (∀ p : Nat.Primes, IsSquare (-1 : ZMod (p : ℕ)) ↔
      (p : ℕ) = 2 ∨ ∃ k : ℕ, (p : ℕ) = 4 * k + 1) ∧
    (ulprSquarePrimes.Infinite ∧ ulprSquarePrimesᶜ.Infinite) ∧
    ∃ U V : Ultrafilter Nat.Primes, UlprIsNonprincipal U ∧ UlprIsNonprincipal V ∧
      IsSquare (-1 : UlprPrimeField U) ∧ ¬ IsSquare (-1 : UlprPrimeField V) := by
  have h1 : ∀ p : Nat.Primes, IsSquare (-1 : ZMod (p : ℕ)) ↔
      (p : ℕ) = 2 ∨ ∃ k : ℕ, (p : ℕ) = 4 * k + 1 := fun p => by
    refine ZMod.exists_sq_eq_neg_one_iff.trans ⟨fun h => ?_, ?_⟩
    · by_cases h2 : 2 ∣ (p : ℕ)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_two p.2).1 h2).symm
      · exact Or.inr ⟨(p : ℕ) / 4, by omega⟩
    · rintro (h2 | ⟨k, hk⟩) <;> omega
  have h2 : ulprSquarePrimes.Infinite := ulpr_infinite_primes (r := 1) (by decide)
    fun p hp => Or.inr ⟨(p : ℕ) / 4, by omega⟩
  have h3 : ulprSquarePrimesᶜ.Infinite := ulpr_infinite_primes (r := 3) (by decide) fun p hp => by
    rintro (h | ⟨k, hk⟩) <;> omega
  obtain ⟨U, hU, hSU⟩ := ulpr_exists_nonprincipal h2
  obtain ⟨V, hV, hSV⟩ := ulpr_exists_nonprincipal h3
  refine ⟨h1, ⟨h2, h3⟩, U, V, hU, hV, (ulpr_square_iff U).2 ?_, fun h => ?_⟩
  · exact Filter.mem_of_superset hSU fun p hp => (h1 p).2 hp
  · have h4 : ∀ᶠ p in (V : Filter Nat.Primes), p ∈ ulprSquarePrimesᶜ := hSV
    obtain ⟨p, hp, hp'⟩ := (((ulpr_square_iff V).1 h).and h4).exists
    exact hp' ((h1 p).1 hp)

end PrimeFields

/-! ### Ultrapowers and reducts -/

section Ultrapowers

variable {I : Type w}

/-- **Definition (Ultrapower).** Let `M` be an `L`-structure and `U` an ultrafilter on `I`. The
ultrapower `M^I / U` is the ultraproduct of the family with `Mᵢ = M` for each `i ∈ I`.

In Lean: the ultraproduct of the constant family.

Partial: The diagonal map is left out here; it is `ulprDiagonal`. -/
@[book "def:ulpr-ultrapower"]
abbrev UlprUltrapower (U : Ultrafilter I) (M : Type w') : Type (max w w') :=
  LskUltraproduct U fun _ : I => M

/-- **Definition (Ultrapower, the diagonal map).** The diagonal map `d : M → M^I / U` sends `m` to
the class of the constant function with the value `m`.

Partial: The ultrapower is left out here as a separate notion; it is `UlprUltrapower`. -/
@[book "def:ulpr-ultrapower"]
def ulprDiagonal (U : Ultrafilter I) (M : Type w') : M → UlprUltrapower U M :=
  fun m => ulprMk U fun _ => m

variable (L : Language.{u, v})

/-- The diagonal map as an elementary embedding. -/
def ulprDiagonalEmbedding (U : Ultrafilter I) (M : Type w') [L.Structure M] [Nonempty M] :
    M ↪ₑ[L] UlprUltrapower U M where
  toFun := ulprDiagonal U M
  map_formula' _ φ x := lsk_diagonal U M φ x

/-- **Proposition (Reducts and ultraproducts).** Let `(M'ᵢ)` be a family of `L'`-structures, and
let `Mᵢ = M'ᵢ ↾ L`. Then `(∏ M'ᵢ / U) ↾ L = ∏ Mᵢ / U`.

In Lean: `φ : L →ᴸ L'` is the inclusion of the languages, or any other map of languages. Both
sides are `L`-structures on the same type, the set of the classes, and the statement says that
they are equal. -/
@[book "prop:ulpr-reduct"]
theorem ulpr_reduct {L : Language.{u, v}} {L' : Language.{u', v'}} (φ : L →ᴸ L')
    (U : Ultrafilter I) (M : I → Type w') [∀ i, L'.Structure (M i)] :
    φ.reduct (LskUltraproduct U M) =
      @Ultraproduct.structure I M U L fun i => φ.reduct (M i) := by
  let _ : ∀ i, L.Structure (M i) := fun i => φ.reduct (M i)
  refine Structure.ext (funext fun n => funext fun f => funext fun x => ?_)
    (funext fun n => funext fun R => funext fun x => ?_)
  · obtain ⟨b, rfl⟩ := ulpr_exists_tuple x
    exact (Ultraproduct.funMap_cast (φ.onFunction f) b).trans
      (Ultraproduct.funMap_cast (L := L) f b).symm
  · obtain ⟨b, rfl⟩ := ulpr_exists_tuple x
    exact propext ((ulpr_relMap (φ.onRelation R) b).trans (ulpr_relMap (L := L) R b).symm)

end Ultrapowers

/-! ### Ultraproducts of sets and of functions -/

section Internal

variable {I : Type w} {U : Ultrafilter I} {M : I → Type w'}

/-- The ultraproduct `∏ Dᵢ / U` of the sets `Dᵢ ⊆ Mᵢ^k`: the set of the tuples `[b]` with
`b(i) ∈ Dᵢ` for almost all `i`. A set of this form is called internal. -/
def ulprInternal (U : Ultrafilter I) {k : ℕ} (D : ∀ i, Set (Fin k → M i)) :
    Set (Fin k → LskUltraproduct U M) :=
  {x | ∃ b : Fin k → ∀ i, M i,
    ulprTuple U b = x ∧ ∀ᶠ i in (U : Filter I), (fun j => b j i) ∈ D i}

/-- Whether `[b]` belongs to an internal set does not depend on the functions in the classes. -/
theorem ulpr_mem_internal {k : ℕ} {D : ∀ i, Set (Fin k → M i)} {b : Fin k → ∀ i, M i} :
    ulprTuple U b ∈ ulprInternal U D ↔ ∀ᶠ i in (U : Filter I), (fun j => b j i) ∈ D i := by
  refine ⟨?_, fun h => ⟨b, rfl, h⟩⟩
  rintro ⟨b', hb', h⟩
  exact (h.and (ulpr_tuple_eq.1 hb')).mono fun i hi => hi.2 ▸ hi.1

/-- **Proposition (Definable sets have ultraproducts), part 1.** Let `M = ∏ Mᵢ / U`, let
`φ(x, y)` be an `L`-formula, and let `a` be a tuple of functions in `∏ Mᵢ` of the length of `y`.
If `Dᵢ = φ(Mᵢ, a(i))` for almost all `i`, then `∏ Dᵢ / U = φ(M, [a])`.

Partial: Part 2, on functions, is left out here; it is `ulpr_internal_functions`. -/
@[book "prop:ulpr-definable-sets"]
theorem ulpr_definable_sets {L : Language.{u, v}} [∀ i, L.Structure (M i)]
    [∀ i, Nonempty (M i)] {k m : ℕ} (φ : L.Formula (Fin k ⊕ Fin m)) (a : Fin m → ∀ i, M i)
    (D : ∀ i, Set (Fin k → M i))
    (h : ∀ᶠ i in (U : Filter I), D i = {x | φ.Realize (Sum.elim x fun j => a j i)}) :
    ulprInternal U D = {x | φ.Realize (Sum.elim x (ulprTuple U a))} := by
  ext x
  obtain ⟨b, rfl⟩ := ulpr_exists_tuple x
  have h1 : Sum.elim (ulprTuple U b) (ulprTuple U a) = ulprTuple U (Sum.elim b a) :=
    funext fun s => by cases s <;> rfl
  have h2 : ∀ i, (Sum.elim (fun j => b j i) fun j => a j i) = fun s => Sum.elim b a s i :=
    fun i => funext fun s => by cases s <;> rfl
  have h3 : φ.Realize (Sum.elim (ulprTuple U b) (ulprTuple U a)) ↔
      ∀ᶠ i in (U : Filter I), φ.Realize (Sum.elim (fun j => b j i) fun j => a j i) := by
    rw [h1]
    simp only [h2]
    exact Ultraproduct.realize_formula_cast φ (Sum.elim b a)
  refine ulpr_mem_internal.trans ((Filter.eventually_congr (h.mono fun i hi => ?_)).trans h3.symm)
  rw [hi]
  exact Iff.rfl

variable {k l : ℕ} {D : ∀ i, Set (Fin k → M i)} {E : ∀ i, Set (Fin l → M i)}

/-- The values `fᵢ(b(i)) = c(i)` at one index. -/
def UlprValue (f : ∀ i, D i → E i) (b : Fin k → ∀ i, M i) (c : Fin l → ∀ i, M i) (i : I) : Prop :=
  ∃ h : (fun j => b j i) ∈ D i, (f i ⟨fun j => b j i, h⟩ : Fin l → M i) = fun j => c j i

/-- The class of `i ↦ fᵢ(b(i))` depends only on the class of `b`. -/
theorem ulpr_value_unique {f : ∀ i, D i → E i} {b b' : Fin k → ∀ i, M i}
    {c c' : Fin l → ∀ i, M i} (h : ulprTuple U b = ulprTuple U b')
    (hc : ∀ᶠ i in (U : Filter I), UlprValue f b c i)
    (hc' : ∀ᶠ i in (U : Filter I), UlprValue f b' c' i) : ulprTuple U c = ulprTuple U c' := by
  refine ulpr_tuple_eq.2 (((ulpr_tuple_eq.1 h).and (hc.and hc')).mono ?_)
  rintro i ⟨hb, ⟨h1, h2⟩, h3, h4⟩
  rw [← h2, ← h4]
  exact congrArg (fun x : D i => (f i x : Fin l → M i)) (Subtype.ext hb)

/-- **Proposition (Definable sets have ultraproducts), part 2.** For each `i` let `fᵢ : Dᵢ → Eᵢ`
be a function, with `Dᵢ ⊆ Mᵢ^k` and `Eᵢ ⊆ Mᵢ^l`. Then `[b] ↦ [i ↦ fᵢ(b(i))]`, with any values at
the indices `i` with `b(i) ∉ Dᵢ`, is a function `f` from `∏ Dᵢ / U` to `∏ Eᵢ / U`. It is injective
if `fᵢ` is injective for almost all `i`, and onto if `fᵢ` is onto for almost all `i`.

In Lean: `F([b]) = [c]` for all functions `b` and `c` with `fᵢ(b(i)) = c(i)` for almost all `i`,
so the values of `c` at the other indices do not matter.

Partial: Part 1, on definable sets, is left out here; it is `ulpr_definable_sets`. -/
@[book "prop:ulpr-definable-sets"]
theorem ulpr_internal_functions [∀ i, Nonempty (M i)] (f : ∀ i, D i → E i) :
    ∃ F : ulprInternal U D → ulprInternal U E,
      (∀ (b : Fin k → ∀ i, M i) (c : Fin l → ∀ i, M i) (hb : ulprTuple U b ∈ ulprInternal U D),
        (∀ᶠ i in (U : Filter I), UlprValue f b c i) →
          (F ⟨ulprTuple U b, hb⟩ : Fin l → LskUltraproduct U M) = ulprTuple U c) ∧
      ((∀ᶠ i in (U : Filter I), Function.Injective (f i)) → Function.Injective F) ∧
      ((∀ᶠ i in (U : Filter I), Function.Surjective (f i)) → Function.Surjective F) := by
  classical
  have key : ∀ x : ulprInternal U D, ∃ (y : ulprInternal U E) (b : Fin k → ∀ i, M i)
      (c : Fin l → ∀ i, M i), ulprTuple U b = x ∧ ulprTuple U c = y ∧
        ∀ᶠ i in (U : Filter I), UlprValue f b c i := by
    rintro ⟨x, b, hb, hD⟩
    let c : Fin l → ∀ i, M i := fun j i =>
      if h : (fun j => b j i) ∈ D i then (f i ⟨fun j => b j i, h⟩ : Fin l → M i) j
      else Classical.arbitrary (M i)
    have hc : ∀ i (h : (fun j => b j i) ∈ D i),
        (f i ⟨fun j => b j i, h⟩ : Fin l → M i) = fun j => c j i := by
      intro i h
      have hj : ∀ j, c j i = (f i ⟨fun j => b j i, h⟩ : Fin l → M i) j := fun j => dite_eq_left h
      exact funext fun j => (hj j).symm
    refine ⟨⟨ulprTuple U c, ulpr_mem_internal.2 (hD.mono fun i h => ?_)⟩, b, c, hb, rfl,
      hD.mono fun i h => ⟨h, hc i h⟩⟩
    rw [← hc i h]
    exact (f i _).2
  choose F b c hb hc hF using key
  have hval : ∀ (b' : Fin k → ∀ i, M i) (c' : Fin l → ∀ i, M i)
      (hb' : ulprTuple U b' ∈ ulprInternal U D), (∀ᶠ i in (U : Filter I), UlprValue f b' c' i) →
        (F ⟨ulprTuple U b', hb'⟩ : Fin l → LskUltraproduct U M) = ulprTuple U c' :=
    fun b' c' hb' h => (hc ⟨_, hb'⟩).symm.trans (ulpr_value_unique (hb ⟨_, hb'⟩) (hF ⟨_, hb'⟩) h)
  refine ⟨F, hval, fun hinj x x' hxx => ?_, fun hsurj y => ?_⟩
  · have h1 : ulprTuple U (c x) = ulprTuple U (c x') := by rw [hc x, hc x', hxx]
    have h2 : ulprTuple U (b x) = ulprTuple U (b x') := by
      refine ulpr_tuple_eq.2 ((hinj.and ((ulpr_tuple_eq.1 h1).and ((hF x).and (hF x')))).mono ?_)
      rintro i ⟨hi, hcc, ⟨h3, h4⟩, h5, h6⟩
      exact congrArg Subtype.val (hi (Subtype.ext (h4.trans (hcc.trans h6.symm))))
    exact Subtype.ext ((hb x).symm.trans (h2.trans (hb x')))
  · obtain ⟨y, c', hc', hE⟩ := y
    let b' : Fin k → ∀ i, M i := fun j i =>
      if h : ∃ d : D i, (f i d : Fin l → M i) = fun j => c' j i then (h.choose : Fin k → M i) j
      else Classical.arbitrary (M i)
    have hb' : ∀ i (h : ∃ d : D i, (f i d : Fin l → M i) = fun j => c' j i),
        (fun j => b' j i) = (h.choose : Fin k → M i) := fun i h => funext fun j => dite_eq_left h
    have hv : ∀ᶠ i in (U : Filter I), UlprValue f b' c' i := by
      refine (hsurj.and hE).mono ?_
      rintro i ⟨hs, hi⟩
      obtain ⟨d, hd⟩ := hs ⟨_, hi⟩
      have h : ∃ d : D i, (f i d : Fin l → M i) = fun j => c' j i := ⟨d, congrArg Subtype.val hd⟩
      have h1 : (fun j => b' j i) ∈ D i := by
        rw [hb' i h]
        exact h.choose.2
      refine ⟨h1, ?_⟩
      rw [← h.choose_spec]
      exact congrArg (fun x : D i => (f i x : Fin l → M i)) (Subtype.ext (hb' i h))
    have hD : ulprTuple U b' ∈ ulprInternal U D :=
      ulpr_mem_internal.2 (hv.mono fun i hi => hi.1)
    exact ⟨⟨_, hD⟩, Subtype.ext ((hval b' c' hD hv).trans hc')⟩

end Internal

end Math3.F8
