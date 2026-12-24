/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.FieldTheory.SplittingField.Construction
import Math3.Core

/-!
# A5 Galois Theory, Chapter 4: separability and normality

This file states the chapter on separable and normal extensions. It covers:

* the formal derivative, its rules and multiple roots;
* separable polynomials, elements and extensions, and the case of characteristic 0;
* the form of an inseparable polynomial in characteristic $p$;
* perfect fields and separability in a tower;
* normal extensions, splitting fields and the normal closure;
* the count of embeddings, the separable degree and the bound on automorphisms;
* the primitive element theorem.

Not stated here: the extension $\mathbb{F}_p(s, t) / \mathbb{F}_p(s^p, t^p)$ with no primitive
element. The handbook gives the reason.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u v w

open Polynomial Module IntermediateField

namespace Math3.A5

variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]

/-- **Formal derivative.** Let $K$ be a field and
$f = a_0 + a_1x + a_2x^2 + \dots + a_nx^n \in K[x]$. The formal derivative of $f$ is
$f' = a_1 + 2a_2x + 3a_3x^2 + \dots + na_nx^{n-1} \in K[x]$.

In Lean: the sum over the coefficients of `f`; it is Mathlib's `Polynomial.derivative`. -/
@[book "def:sepn-formal-derivative"]
noncomputable def formalDerivativeBook {K : Type u} [Field K] (f : K[X]) : K[X] :=
  f.sum fun n a => C (a * n) * X ^ (n - 1)

/-- The book's formal derivative is Mathlib's `Polynomial.derivative`. -/
theorem sepn_formal_derivative {K : Type u} [Field K] (f : K[X]) :
    formalDerivativeBook f = derivative f :=
  (derivative_apply f).symm

/-- **Rules for the formal derivative.** Let $f, g \in K[x]$, $c \in K$ and $n \geq 1$. Then
$(f + g)' = f' + g'$ and $(cf)' = cf'$; $(fg)' = f'g + fg'$; $(f^n)' = nf^{n-1}f'$; and
$f' = 0$ when $f$ is constant.

In Lean: `derivative_add`, `derivative_C_mul`, `derivative_mul`, `derivative_pow` and
`derivative_C`. The power rule holds for every $n$. -/
@[book "prop:sepn-derivative-rules"]
theorem sepn_derivative_rules {K : Type u} [Field K] (f g : K[X]) (c : K) (n : ℕ) :
    derivative (f + g) = derivative f + derivative g ∧
      derivative (C c * f) = C c * derivative f ∧
      derivative (f * g) = derivative f * g + f * derivative g ∧
      derivative (f ^ n) = C (n : K) * f ^ (n - 1) * derivative f ∧
      derivative (C c) = 0 :=
  ⟨derivative_add, derivative_C_mul c f, derivative_mul, derivative_pow f n, derivative_C⟩

/-- **Multiple roots and the derivative.** Let $f \in K[x]$ be nonzero.
1. A root $\alpha$ of $f$ in an extension $L$ is a multiple root exactly when $f'(\alpha) = 0$.
2. The monic gcd $d = \gcd(f, f')$ is the same whether it is computed in $K[x]$ or in $L[x]$.
3. $f$ has a multiple root in some extension of $K$ exactly when $d \neq 1$. The multiple roots
of $f$ are then the roots of $d$.
4. If $K$ has characteristic 0, a root of $f$ of multiplicity $m$ is a root of $f'$ of
multiplicity $m - 1$.

In Lean: `one_lt_rootMultiplicity_iff_isRoot`, `gcd_map`, `nodup_roots_iff_of_splits` with
`separable_map`, and `derivative_rootMultiplicity_of_root`. Part 3 says that the roots of $f$ in
its splitting field are distinct exactly when $f$ and $f'$ are coprime.

Partial: The gcd is the one of the Euclidean algorithm and is not made monic. The statement that
the multiple roots of $f$ are the roots of $d$ is left out. -/
@[book "thm:sepn-multiple-root"]
theorem sepn_multiple_root [DecidableEq K] [DecidableEq L] {f : K[X]} (hf : f ≠ 0) :
    (∀ α : L, aeval α f = 0 →
      (1 < (f.map (algebraMap K L)).rootMultiplicity α ↔ aeval α (derivative f) = 0)) ∧
    EuclideanDomain.gcd (f.map (algebraMap K L)) ((derivative f).map (algebraMap K L)) =
      (EuclideanDomain.gcd f (derivative f)).map (algebraMap K L) ∧
    ((f.map (algebraMap K f.SplittingField)).roots.Nodup ↔ IsCoprime f (derivative f)) ∧
    (CharZero K → ∀ α : L, aeval α f = 0 →
      (derivative (f.map (algebraMap K L))).rootMultiplicity α =
        (f.map (algebraMap K L)).rootMultiplicity α - 1) := by
  refine ⟨fun α hα => ?_, gcd_map _, ?_, fun hK α hα => ?_⟩
  · rw [one_lt_rootMultiplicity_iff_isRoot (map_ne_zero hf), derivative_map, IsRoot.def,
      IsRoot.def, eval_map_algebraMap, eval_map_algebraMap]
    exact and_iff_right hα
  · exact (nodup_roots_iff_of_splits (map_ne_zero hf) (SplittingField.splits f)).trans
      (separable_map _)
  · have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    apply derivative_rootMultiplicity_of_root
    rwa [IsRoot.def, eval_map_algebraMap]

/-- **Separable.** Let $K$ be a field.
1. A polynomial $f \in K[x]$ of degree at least 1 is a separable polynomial when it has no
multiple root in a splitting field.
2. An element $\alpha \in L$ that is algebraic over $K$ is a separable element over $K$ when its
minimal polynomial over $K$ is separable.
3. An algebraic extension $L/K$ is a separable extension when every element of $L$ is separable
over $K$.

In Lean: part 1 asks that the roots of `f` in `SplittingField f` have no repeats. The bridges
below give Mathlib's `Polynomial.Separable`, `IsSeparable` and `Algebra.IsSeparable`. -/
@[book "def:sepn-separable"]
def IsSeparablePolyBook {K : Type u} [Field K] (f : K[X]) : Prop :=
  (f.map (algebraMap K f.SplittingField)).roots.Nodup

/-- **Separable.** Part 2: the minimal polynomial is separable. -/
@[book "def:sepn-separable"]
def IsSeparableEltBook (α : L) : Prop :=
  IsSeparablePolyBook (minpoly K α)

/-- **Separable.** Part 3: every element is separable. -/
@[book "def:sepn-separable"]
def IsSeparableExtBook : Prop :=
  ∀ α : L, IsSeparableEltBook K L α

/-- For a nonzero polynomial, the book's separability is Mathlib's `Polynomial.Separable`. -/
theorem sepn_separable_poly {f : K[X]} (hf : f ≠ 0) : IsSeparablePolyBook f ↔ f.Separable :=
  (nodup_roots_iff_of_splits (map_ne_zero hf) (SplittingField.splits f)).trans (separable_map _)

/-- For an algebraic element, the book's separability is Mathlib's `IsSeparable`. -/
theorem sepn_separable_elt {α : L} (hα : IsIntegral K α) :
    IsSeparableEltBook K L α ↔ IsSeparable K α :=
  sepn_separable_poly K (minpoly.ne_zero hα)

/-- For an algebraic extension, the book's separability is Mathlib's `Algebra.IsSeparable`. -/
theorem sepn_separable_ext [Algebra.IsAlgebraic K L] :
    IsSeparableExtBook K L ↔ Algebra.IsSeparable K L := by
  have hint : ∀ α : L, IsIntegral K α := fun α => Algebra.IsIntegral.isIntegral α
  refine ⟨fun h => ⟨fun α => (sepn_separable_elt K L (hint α)).mp (h α)⟩, fun h α => ?_⟩
  exact (sepn_separable_elt K L (hint α)).mpr (Algebra.IsSeparable.isSeparable K α)

/-- **Irreducible polynomials and the derivative.** Let $f \in K[x]$ be irreducible.
1. $f$ is separable exactly when $f' \neq 0$.
2. If $K$ has characteristic 0, then $f$ is separable. So every algebraic extension of a field
of characteristic 0 is separable.

In Lean: `separable_iff_derivative_ne_zero` and `Irreducible.separable`; the second theorem
gives the extensions. -/
@[book "thm:sepn-char-zero"]
theorem sepn_char_zero {f : K[X]} (hf : Irreducible f) :
    (f.Separable ↔ derivative f ≠ 0) ∧ (CharZero K → f.Separable) :=
  ⟨separable_iff_derivative_ne_zero hf, fun _ => hf.separable⟩

/-- **Irreducible polynomials and the derivative.** Every algebraic extension of a field of
characteristic 0 is separable. -/
@[book "thm:sepn-char-zero"]
theorem sepn_char_zero_ext [CharZero K] [Algebra.IsAlgebraic K L] : Algebra.IsSeparable K L :=
  inferInstance

/-- **The form of an inseparable polynomial.** Let $K$ have characteristic $p > 0$ and
$f \in K[x]$. Then $f' = 0$ exactly when $f = g(x^p)$ for some $g \in K[x]$. An irreducible
inseparable $f$ has the form $g(x^p)$.

In Lean: $g(x^p)$ is `expand K p g`. One way is `expand_contract`, the other is
`derivative_expand`; the second theorem gives the irreducible case. -/
@[book "prop:sepn-inseparable-form"]
theorem sepn_inseparable_form (p : ℕ) [Fact p.Prime] [CharP K p] (f : K[X]) :
    derivative f = 0 ↔ ∃ g : K[X], f = expand K p g := by
  constructor
  · intro h
    exact ⟨contract p f, (expand_contract p h (Fact.out : p.Prime).ne_zero).symm⟩
  · rintro ⟨g, rfl⟩
    rw [derivative_expand]
    simp

/-- **The form of an inseparable polynomial.** An irreducible inseparable $f$ has the form
$g(x^p)$. -/
@[book "prop:sepn-inseparable-form"]
theorem sepn_inseparable_form_irreducible (p : ℕ) [Fact p.Prime] [CharP K p] {f : K[X]}
    (hf : Irreducible f) (hs : ¬ f.Separable) : ∃ g : K[X], f = expand K p g :=
  (sepn_inseparable_form K p f).mp (not_not.mp (mt (separable_iff_derivative_ne_zero hf).mpr hs))

/-- **Perfect field.** A field $K$ is a perfect field when every irreducible polynomial in
$K[x]$ is separable.

In Lean: the bridge below gives Mathlib's `PerfectField`. -/
@[book "def:sepn-perfect"]
def IsPerfectBook : Prop :=
  ∀ f : K[X], Irreducible f → f.Separable

/-- The book's perfect field is Mathlib's `PerfectField`. -/
theorem sepn_perfect : IsPerfectBook K ↔ PerfectField K :=
  ⟨fun h => ⟨fun hf => h _ hf⟩, fun _ _ hf => PerfectField.separable_of_irreducible hf⟩

/-- **Which fields are perfect.**
1. Every field of characteristic 0 is perfect.
2. A field $K$ of characteristic $p > 0$ is perfect exactly when the Frobenius map
$\operatorname{Fr}(a) = a^p$ of $K$ is onto.
3. Every finite field is perfect.

In Lean: `PerfectField.ofCharZero`, `PerfectRing.ofSurjective` with
`PerfectRing.toPerfectField`, `surjective_frobenius` and `PerfectField.ofFinite`. -/
@[book "thm:sepn-perfect-fields"]
theorem sepn_perfect_fields (p : ℕ) [Fact p.Prime] :
    (CharZero K → PerfectField K) ∧
      (∀ [CharP K p], PerfectField K ↔ Function.Surjective (frobenius K p)) ∧
      (Finite K → PerfectField K) := by
  refine ⟨fun _ => inferInstance, ?_, fun _ => inferInstance⟩
  intro _
  refine ⟨fun _ => surjective_frobenius K p, fun h => ?_⟩
  have := PerfectRing.ofSurjective K p h
  exact PerfectRing.toPerfectField K p

/-- **Separability in a tower.** Let $K \subseteq E \subseteq L$ be fields with $L/K$
algebraic. If $\alpha \in L$ is separable over $K$, then $\alpha$ is separable over $E$. If $L/K$
is separable, then $L/E$ and $E/K$ are separable.

In Lean: `IsSeparable.tower_top`, `Algebra.isSeparable_tower_top_of_isSeparable` and
`Algebra.isSeparable_tower_bot_of_isSeparable`. -/
@[book "prop:sepn-tower"]
theorem sepn_tower (E : Type w) [Field E] [Algebra K E] [Algebra E L] [IsScalarTower K E L] :
    (∀ α : L, IsSeparable K α → IsSeparable E α) ∧
      (Algebra.IsSeparable K L → Algebra.IsSeparable E L ∧ Algebra.IsSeparable K E) :=
  ⟨fun _ h => h.tower_top E, fun _ =>
    ⟨Algebra.isSeparable_tower_top_of_isSeparable K E L,
      Algebra.isSeparable_tower_bot_of_isSeparable K E L⟩⟩

/-- **Normal extension.** An algebraic extension $L/K$ is a normal extension when every
irreducible polynomial in $K[x]$ that has a root in $L$ splits over $L$.

In Lean: the bridge below gives Mathlib's `Normal`. -/
@[book "def:sepn-normal"]
def IsNormalBook : Prop :=
  Algebra.IsAlgebraic K L ∧ ∀ f : K[X], Irreducible f → (∃ α : L, aeval α f = 0) →
    (f.map (algebraMap K L)).Splits

/-- The book's normal extension is Mathlib's `Normal`. -/
theorem sepn_normal : IsNormalBook K L ↔ Normal K L := by
  constructor
  · rintro ⟨halg, h⟩
    exact { toIsAlgebraic := halg
            splits' := fun x => h _ (minpoly.irreducible (Algebra.IsIntegral.isIntegral x))
              ⟨x, minpoly.aeval K x⟩ }
  · intro h
    refine ⟨h.toIsAlgebraic, fun f hf ⟨α, hα⟩ => ?_⟩
    have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf.ne_zero
    have heq : f = minpoly K α * C f.leadingCoeff := by
      rw [← minpoly.eq_of_irreducible hf hα, mul_assoc, ← C_mul, inv_mul_cancel₀ hlc, C_1,
        mul_one]
    rw [heq, Polynomial.map_mul, Polynomial.map_C]
    exact (h.splits α).mul (Splits.C _)

/-- **Normal extensions are splitting fields.** A finite extension $L/K$ is normal exactly
when $L$ is a splitting field over $K$ of some polynomial $f \in K[x]$.

In Lean: `Normal.exists_isSplittingField` and `Normal.of_isSplittingField`. -/
@[book "thm:sepn-normal-splitting"]
theorem sepn_normal_splitting [FiniteDimensional K L] :
    Normal K L ↔ ∃ f : K[X], IsSplittingField K L f :=
  ⟨fun _ => Normal.exists_isSplittingField K L, fun ⟨f, _⟩ => Normal.of_isSplittingField f⟩

/-- **Normal closure.** Let $L/K$ be a finite extension. A normal closure of $L/K$ is an
extension $M$ of $L$ such that $M/K$ is normal and no field $N$ with $L \subseteq N \subsetneq M$
is normal over $K$.

In Lean: `N` runs over the intermediate fields of $M/L$; a normal one must be all of $M$. -/
@[book "def:sepn-normal-closure"]
def IsNormalClosureBook (M : Type w) [Field M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] : Prop :=
  Normal K M ∧ ∀ N : IntermediateField L M, Normal K N → N = ⊤

/-- **Counting embeddings.** Let $L/K$ be finite and let $M$ be an extension of $K$ over which
the minimal polynomial of every element of $L$ splits. The number of $K$-embeddings of $L$ into
$M$ is at most $[L : K]$, and it does not depend on the choice of $M$. It equals $[L : K]$
exactly when $L/K$ is separable.

In Lean: the number is Mathlib's `Field.finSepDegree K L`, which does not mention `M`, by
`Field.finSepDegree_eq_of_adjoin_splits`; then `Field.finSepDegree_le_finrank` and
`Field.finSepDegree_eq_finrank_iff`. -/
@[book "thm:sepn-embeddings"]
theorem sepn_embeddings [FiniteDimensional K L] (M : Type w) [Field M] [Algebra K M]
    (hM : ∀ x : L, ((minpoly K x).map (algebraMap K M)).Splits) :
    Nat.card (L →ₐ[K] M) = Field.finSepDegree K L ∧ Nat.card (L →ₐ[K] M) ≤ finrank K L ∧
      (Nat.card (L →ₐ[K] M) = finrank K L ↔ Algebra.IsSeparable K L) := by
  have h : Field.finSepDegree K L = Nat.card (L →ₐ[K] M) :=
    Field.finSepDegree_eq_of_adjoin_splits K L M (IntermediateField.adjoin_univ K L)
      fun s _ => ⟨IsIntegral.of_finite K s, hM s⟩
  rw [← h]
  exact ⟨rfl, Field.finSepDegree_le_finrank (F := K) (E := L),
    Field.finSepDegree_eq_finrank_iff (F := K) (E := L)⟩

/-- **Separable degree.** Let $L/K$ be finite. The separable degree $[L : K]_s$ is the number
of $K$-embeddings of $L$ into a field $M$ as above.

In Lean: $M$ is the algebraic closure of $L$; this is Mathlib's `Field.finSepDegree`. -/
@[book "def:sepn-separable-degree"]
noncomputable def sepDegreeBook : ℕ :=
  Nat.card (L →ₐ[K] AlgebraicClosure L)

/-- The book's separable degree is Mathlib's `Field.finSepDegree`. -/
theorem sepn_separable_degree : sepDegreeBook K L = Field.finSepDegree K L :=
  rfl

/-- **Separable degrees multiply.** Let $K \subseteq E \subseteq L$ with $L/K$ finite. Then
$[L : K]_s = [L : E]_s\,[E : K]_s$, and $L/K$ is separable exactly when $L/E$ and $E/K$ are
separable. If $L = K(\alpha_1, \dots, \alpha_n)$ with each $\alpha_i$ separable over $K$, then
$L/K$ is separable.

In Lean: `Field.finSepDegree_mul_finSepDegree_of_isAlgebraic`, the tower lemmas with
`Algebra.IsSeparable.trans`, and `IntermediateField.isSeparable_adjoin_iff_isSeparable` in the
second theorem. -/
@[book "cor:sepn-separable-tower"]
theorem sepn_separable_tower (E : Type w) [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L] [FiniteDimensional K L] :
    Field.finSepDegree K L = Field.finSepDegree E L * Field.finSepDegree K E ∧
      (Algebra.IsSeparable K L ↔ Algebra.IsSeparable E L ∧ Algebra.IsSeparable K E) := by
  have : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite K E L
  refine ⟨?_, ⟨fun _ => ⟨Algebra.isSeparable_tower_top_of_isSeparable K E L,
    Algebra.isSeparable_tower_bot_of_isSeparable K E L⟩, fun ⟨_, _⟩ =>
      Algebra.IsSeparable.trans (F := K) (E := E) (K := L)⟩⟩
  rw [mul_comm, Field.finSepDegree_mul_finSepDegree_of_isAlgebraic K E L]

/-- **Separable degrees multiply.** An extension generated by separable elements is
separable. -/
@[book "cor:sepn-separable-tower"]
theorem sepn_separable_adjoin {S : Set L} (hS : adjoin K S = ⊤)
    (h : ∀ x ∈ S, IsSeparable K x) : Algebra.IsSeparable K L := by
  have h' := (isSeparable_adjoin_iff_isSeparable (F := K) (S := S)).mpr h
  rw [hS] at h'
  exact AlgEquiv.Algebra.isSeparable IntermediateField.topEquiv

/-- **When the bound on automorphisms is reached.** Let $L/K$ be finite. Then
$\lvert\operatorname{Aut}(L/K)\rvert \leq [L : K]_s \leq [L : K]$, and
$\lvert\operatorname{Aut}(L/K)\rvert = [L : K]$ exactly when $L/K$ is normal and separable.

In Lean: an automorphism followed by the map into the algebraic closure is an embedding; then
`Field.finSepDegree_le_finrank`, `IsGalois.card_aut_eq_finrank`,
`IsGalois.of_card_aut_eq_finrank` and `isGalois_iff`. -/
@[book "prop:sepn-aut-equality"]
theorem sepn_aut_equality [FiniteDimensional K L] :
    Nat.card (L ≃ₐ[K] L) ≤ Field.finSepDegree K L ∧ Field.finSepDegree K L ≤ finrank K L ∧
      (Nat.card (L ≃ₐ[K] L) = finrank K L ↔ Normal K L ∧ Algebra.IsSeparable K L) := by
  refine ⟨?_, Field.finSepDegree_le_finrank (F := K) (E := L), ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩⟩
  · let i : L →ₐ[K] AlgebraicClosure L := IsScalarTower.toAlgHom K L (AlgebraicClosure L)
    have hne : Nat.card (L →ₐ[K] AlgebraicClosure L) ≠ 0 := NeZero.ne (Field.finSepDegree K L)
    have : Finite (L →ₐ[K] AlgebraicClosure L) := Nat.finite_of_card_ne_zero hne
    exact Nat.card_le_card_of_injective (fun σ : L ≃ₐ[K] L => i.comp σ.toAlgHom)
      fun σ τ hστ => AlgEquiv.ext fun x => i.toRingHom.injective (DFunLike.congr_fun hστ x)
  · exact (isGalois_iff.mp (IsGalois.of_card_aut_eq_finrank K L h)).symm
  · have : IsGalois K L := isGalois_iff.mpr ⟨h2, h1⟩
    exact IsGalois.card_aut_eq_finrank K L

/-- **Primitive element theorem.** Every finite separable extension $L/K$ has a primitive
element. More precisely, let $L = K(\alpha, \beta)$ be finite with $\beta$ separable over $K$,
and let $K$ be infinite. Then $L = K(\alpha + c\beta)$ for all but finitely many $c \in K$.

In Lean: `Field.exists_primitive_element`.

Partial: The statement that $\alpha + c\beta$ is a primitive element for all but finitely many
$c \in K$ is left out. -/
@[book "thm:sepn-primitive-element"]
theorem sepn_primitive_element [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    ∃ α : L, K⟮α⟯ = ⊤ :=
  Field.exists_primitive_element K L

end Math3.A5
