/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Algebraic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Trace.Basic
import Math3.Core

/-!
# A5 Galois Theory, Chapter 1: field extensions and degree

This file states the chapter on field extensions and their degree. It covers:

* extensions, subfields, intermediate fields and adjunction;
* algebraic and transcendental elements and the minimal polynomial;
* the structure of a simple algebraic extension and its degree;
* the norm and the trace;
* the degree of a tower, of a compositum, and the field of algebraic elements.

Not stated here: the identification of the matrix of multiplication with a companion matrix.
The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u v

open Polynomial IntermediateField Module

namespace Math3.A5

/-- **Field extension.** A subfield of a field $L$ is a subset $K$ that contains $0$ and $1$ and
is closed under sums, negatives, products and inverses of nonzero elements. A field extension
$L/K$ is a field $L$ together with a subfield $K$.

In Lean: a subfield of `L`, Mathlib's `Subfield L`. The rest of the library writes an extension
as an algebra `[Algebra K L]` between two fields. -/
@[book "def:fext-extension"]
abbrev FieldExtensionBook (L : Type u) [Field L] : Type u :=
  Subfield L

/-- **Homomorphisms of fields are one to one.** Let $K$ and $L$ be fields. Every ring
homomorphism $\sigma \colon K \to L$ is one to one, and its image $\sigma(K)$ is a subfield of
$L$ isomorphic to $K$.

In Lean: `RingHom.injective` and `RingHom.rangeRestrictFieldEquiv` onto `σ.fieldRange`. -/
@[book "prop:fext-hom-injective"]
theorem fext_hom_injective {K L : Type*} [Field K] [Field L] (σ : K →+* L) :
    Function.Injective σ ∧ Nonempty (K ≃+* σ.fieldRange) :=
  ⟨σ.injective, ⟨σ.rangeRestrictFieldEquiv⟩⟩

variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]

/-- **Finite extension.** An extension $L/K$ is a finite extension when $[L : K]$ is finite.
Otherwise we write $[L : K] = \infty$, and the extension is infinite.

In Lean: `L` is a finite dimensional vector space over `K`, Mathlib's `FiniteDimensional K L`.
The degree $[L : K]$ is `Module.rank K L`, a cardinal. -/
@[book "def:fext-finite"]
def IsFiniteExtensionBook : Prop :=
  FiniteDimensional K L

/-- **Degree one.** $[L : K] = 1$ exactly when $L = K$.

In Lean: for an intermediate field `K` of an extension of `F`, `finrank K L = 1` exactly when
`K = ⊤`, Mathlib's `IntermediateField.finrank_eq_one_iff_eq_top`. -/
@[book "prop:fext-degree-one"]
theorem fext_degree_one {F : Type*} [Field F] [Algebra F L] (E : IntermediateField F L) :
    finrank E L = 1 ↔ E = ⊤ :=
  IntermediateField.finrank_eq_one_iff_eq_top

/-- **Intermediate field.** Let $L/K$ be an extension. An intermediate field of $L/K$ is a
subfield $E$ of $L$ with $K \subseteq E \subseteq L$. The intermediate fields, ordered by
inclusion, form the lattice of intermediate fields of $L/K$.

In Lean: Mathlib's `IntermediateField K L`, with its complete lattice. -/
@[book "def:fext-intermediate"]
abbrev IntermediateFieldBook : Type v :=
  IntermediateField K L

/-- The intermediate fields form a complete lattice. -/
example : CompleteLattice (IntermediateFieldBook K L) := inferInstance

/-- **Adjoining elements.** Let $L/K$ be an extension and let $S \subseteq L$. The field $K(S)$
is the intersection of all subfields of $L$ that contain $K$ and $S$.

In Lean: the intersection as written; it is Mathlib's `IntermediateField.adjoin K S` by
`fext_adjoin` below. -/
@[book "def:fext-adjoin"]
def AdjoinBook (S : Set L) : IntermediateField K L :=
  sInf {E : IntermediateField K L | S ⊆ E}

/-- **Simple extension.** An extension $L/K$ is a simple extension when $L = K(\alpha)$ for one
element $\alpha$.

In Lean: there is an `α` with `K⟮α⟯ = ⊤`. -/
@[book "def:fext-adjoin"]
def IsSimpleExtensionBook : Prop :=
  ∃ α : L, K⟮α⟯ = ⊤

/-- The intersection of the book is Mathlib's `IntermediateField.adjoin`. -/
theorem fext_adjoin (S : Set L) : AdjoinBook K L S = IntermediateField.adjoin K S :=
  le_antisymm (sInf_le (subset_adjoin K S))
    (le_sInf fun _ h => (IntermediateField.adjoin_le_iff).2 h)

/-- **The elements of K(S).** Let $L/K$ be an extension and $\alpha_1, \dots, \alpha_n \in L$.
(1) $K(\alpha_1, \dots, \alpha_n)$ is the set of the quotients
$f(\alpha_1, \dots, \alpha_n)/g(\alpha_1, \dots, \alpha_n)$ with
$f, g \in K[x_1, \dots, x_n]$ and $g(\alpha_1, \dots, \alpha_n) \neq 0$.
(2) $K(\alpha_1, \dots, \alpha_n) = K(\alpha_1, \dots, \alpha_{n-1})(\alpha_n)$.
(3) For any $S \subseteq L$, $K(S)$ is the union of the fields $K(T)$ for the finite subsets $T$
of $S$.

In Lean: for any set `S` of generators, with polynomials in the variables `S`; the second part
for a set `S` and one more element; the third part as membership. The quotients with a zero
denominator are the element `0`, which is a quotient with denominator `1`. -/
@[book "prop:fext-adjoin-quotients"]
theorem fext_adjoin_quotients (S : Set L) (α : L) :
    (∀ x : L, x ∈ IntermediateField.adjoin K S ↔ ∃ f g : MvPolynomial S K,
      x = MvPolynomial.aeval Subtype.val f / MvPolynomial.aeval Subtype.val g) ∧
    (IntermediateField.adjoin (IntermediateField.adjoin K S) {α}).restrictScalars K =
      IntermediateField.adjoin K (S ∪ {α}) ∧
    (∀ x : L, x ∈ IntermediateField.adjoin K S ↔
      ∃ T : Finset L, (T : Set L) ⊆ S ∧ x ∈ IntermediateField.adjoin K (T : Set L)) :=
  ⟨fun x => IntermediateField.mem_adjoin_iff K x, IntermediateField.adjoin_adjoin_left K S {α},
    fun _ => ⟨IntermediateField.exists_finset_of_mem_adjoin, fun ⟨_, hT, hx⟩ =>
      IntermediateField.adjoin.mono K _ _ hT hx⟩⟩

/-- **One generator for two square roots.** $\mathbb{Q}(\sqrt 2, \sqrt 3) =
\mathbb{Q}(\sqrt 2 + \sqrt 3)$. In particular $\mathbb{Q}(\sqrt 2, \sqrt 3)/\mathbb{Q}$ is a
simple extension.

In Lean: inside `ℝ`, with `Real.sqrt`. With $a = \sqrt 2 + \sqrt 3$ one has
$\sqrt 2 = (a^3 - 9a)/2$ and $\sqrt 3 = (11a - a^3)/2$. -/
@[book "prop:fext-sqrt2-sqrt3"]
theorem fext_sqrt2_sqrt3 :
    IntermediateField.adjoin ℚ ({Real.sqrt 2, Real.sqrt 3} : Set ℝ) =
      IntermediateField.adjoin ℚ {Real.sqrt 2 + Real.sqrt 3} := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set E := IntermediateField.adjoin ℚ {Real.sqrt 2 + Real.sqrt 3}
  have ha : Real.sqrt 2 + Real.sqrt 3 ∈ E := IntermediateField.mem_adjoin_simple_self ℚ _
  have e2 : Real.sqrt 2 =
      ((Real.sqrt 2 + Real.sqrt 3) ^ 3 - 9 * (Real.sqrt 2 + Real.sqrt 3)) / 2 := by
    linear_combination (-(Real.sqrt 2 + 3 * Real.sqrt 3) / 2) * h2 +
      (-(3 * Real.sqrt 2 + Real.sqrt 3) / 2) * h3
  have e3 : Real.sqrt 3 =
      (11 * (Real.sqrt 2 + Real.sqrt 3) - (Real.sqrt 2 + Real.sqrt 3) ^ 3) / 2 := by
    linear_combination ((Real.sqrt 2 + 3 * Real.sqrt 3) / 2) * h2 +
      ((3 * Real.sqrt 2 + Real.sqrt 3) / 2) * h3
  have hn : ∀ n : ℕ, (n : ℝ) ∈ E := fun n => IntermediateField.natCast_mem E n
  have h9 : (9 : ℝ) ∈ E := by exact_mod_cast hn 9
  have h11 : (11 : ℝ) ∈ E := by exact_mod_cast hn 11
  have h2' : (2 : ℝ) ∈ E := by exact_mod_cast hn 2
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl)
    · rw [e2]
      exact div_mem (sub_mem (pow_mem ha 3) (mul_mem h9 ha)) h2'
    · rw [e3]
      exact div_mem (sub_mem (mul_mem h11 ha) (pow_mem ha 3)) h2'
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact add_mem (IntermediateField.subset_adjoin ℚ _ (by simp))
      (IntermediateField.subset_adjoin ℚ _ (by simp))

/-- **Algebraic and transcendental elements.** Let $L/K$ be an extension and $\alpha \in L$.
Then $\alpha$ is algebraic over $K$ when $f(\alpha) = 0$ for some nonzero $f \in K[x]$, and
transcendental over $K$ otherwise.

In Lean: the condition as written, which is Mathlib's `IsAlgebraic K α` by definition;
Mathlib's `Transcendental K α` is its negation. -/
@[book "def:fext-algebraic"]
def IsAlgebraicBook (α : L) : Prop :=
  ∃ f : K[X], f ≠ 0 ∧ aeval α f = 0

/-- The condition of the book is Mathlib's `IsAlgebraic`. -/
theorem fext_algebraic (α : L) : IsAlgebraicBook K L α ↔ IsAlgebraic K α :=
  Iff.rfl

/-- **Minimal polynomial of an element.** Let $\alpha$ be algebraic over $K$. The minimal
polynomial of an element $\alpha$ over $K$ is the monic polynomial $m_\alpha$ that generates the
kernel of $\operatorname{ev}_\alpha$. The degree of an algebraic element $\alpha$ over $K$ is
$\deg m_\alpha$.

In Lean: the condition on `m`, and the degree of Mathlib's `minpoly K α`. By `fext_minpoly`
below, `minpoly K α` satisfies the condition. -/
@[book "def:fext-minimal-polynomial"]
def IsMinimalPolynomialBook (α : L) (m : K[X]) : Prop :=
  m.Monic ∧ RingHom.ker (aeval α : K[X] →ₐ[K] L) = Ideal.span {m}

/-- The degree of an algebraic element, the degree of its minimal polynomial. -/
@[book "def:fext-minimal-polynomial"]
noncomputable def degreeBook (α : L) : ℕ :=
  (minpoly K α).natDegree

/-- Mathlib's `minpoly K α` is the monic generator of the kernel of evaluation. -/
theorem fext_minpoly {α : L} (hα : IsIntegral K α) :
    IsMinimalPolynomialBook K L α (minpoly K α) :=
  ⟨minpoly.monic hα, minpoly.ker_aeval_eq_span_minpoly K α⟩

/-- **Recognizing the minimal polynomial.** Let $\alpha$ be algebraic over $K$. (1) $m_\alpha$ is
irreducible over $K$. (2) If $f \in K[x]$ is monic and irreducible and $f(\alpha) = 0$, then
$f = m_\alpha$. (3) $m_\alpha$ is the monic polynomial of least degree with $\alpha$ as a root.

In Lean: `minpoly.irreducible`, `minpoly.eq_of_irreducible_of_monic`, and `minpoly.min` with
`minpoly.monic` and `minpoly.aeval`. -/
@[book "prop:fext-minpoly-unique"]
theorem fext_minpoly_unique {α : L} (hα : IsIntegral K α) :
    Irreducible (minpoly K α) ∧
    (∀ f : K[X], f.Monic → Irreducible f → aeval α f = 0 → f = minpoly K α) ∧
    ((minpoly K α).Monic ∧ aeval α (minpoly K α) = 0 ∧
      ∀ f : K[X], f.Monic → aeval α f = 0 → (minpoly K α).degree ≤ f.degree) :=
  ⟨minpoly.irreducible hα, fun _ hm hi hr => minpoly.eq_of_irreducible_of_monic hi hr hm,
    minpoly.monic hα, minpoly.aeval K α, fun _ hm hr => minpoly.min K α hm hr⟩

/-- **The structure of a simple algebraic extension.** Let $L/K$ be an extension, and let
$\alpha \in L$ be algebraic over $K$ with minimal polynomial $m$ of degree $n$. Then (1)
$K[\alpha] = K(\alpha)$; (2) the map $K[x]/(m) \to K(\alpha)$, $f + (m) \mapsto f(\alpha)$, is an
isomorphism of fields; (3) the elements $1, \alpha, \dots, \alpha^{n-1}$ form a basis of
$K(\alpha)$ over $K$.

In Lean: `IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic`,
`IntermediateField.adjoinRootEquivAdjoin`, where `α` in `K⟮α⟯` is `AdjoinSimple.gen K α`,
and the power basis `IntermediateField.adjoin.powerBasis`, whose basis is the powers of
its generator. -/
@[book "thm:fext-simple-structure"]
theorem fext_simple_structure {α : L} (hα : IsIntegral K α) :
    K⟮α⟯.toSubalgebra = Algebra.adjoin K {α} ∧
    (∃ e : AdjoinRoot (minpoly K α) ≃ₐ[K] K⟮α⟯,
      ∀ f : K[X], e (AdjoinRoot.mk _ f) = aeval (AdjoinSimple.gen K α) f) ∧
    (∃ pb : PowerBasis K K⟮α⟯, pb.gen = AdjoinSimple.gen K α ∧
      pb.dim = (minpoly K α).natDegree) := by
  refine ⟨IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα.isAlgebraic,
    ⟨IntermediateField.adjoinRootEquivAdjoin K hα, fun f => ?_⟩,
    ⟨IntermediateField.adjoin.powerBasis hα, IntermediateField.adjoin.powerBasis_gen hα,
      IntermediateField.adjoin.powerBasis_dim hα⟩⟩
  rw [← AdjoinRoot.aeval_eq, ← IntermediateField.adjoinRootEquivAdjoin_apply_root K hα]
  exact (aeval_algHom_apply (IntermediateField.adjoinRootEquivAdjoin K hα :
    AdjoinRoot (minpoly K α) →ₐ[K] K⟮α⟯) _ f).symm

/-- **The degree of K(α).** Let $L/K$ be an extension and $\alpha \in L$. (1) If $\alpha$ is
algebraic over $K$, then $[K(\alpha) : K] = \deg m_\alpha$. (2) $\alpha$ is algebraic over $K$
exactly when $[K(\alpha) : K]$ is finite.

In Lean: `IntermediateField.adjoin.finrank`, and `IntermediateField.adjoin.finiteDimensional`
with `IsIntegral.of_finite` for the generator. -/
@[book "thm:fext-degree-minpoly"]
theorem fext_degree_minpoly (α : L) :
    (IsIntegral K α → finrank K K⟮α⟯ = (minpoly K α).natDegree) ∧
    (IsAlgebraic K α ↔ FiniteDimensional K K⟮α⟯) := by
  refine ⟨IntermediateField.adjoin.finrank, ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact IntermediateField.adjoin.finiteDimensional h.isIntegral
  · have := (IsIntegral.of_finite K (AdjoinSimple.gen K α)).map
      (IsScalarTower.toAlgHom K K⟮α⟯ L)
    exact this.isAlgebraic

/-- **Adjoining a transcendental element.** Let $t \in L$ be transcendental over $K$. Then
$K[t] \cong K[x]$, and $K(t)$ is isomorphic to the field $K(x)$ of rational functions, by the
map $f(x)/g(x) \mapsto f(t)/g(t)$. In particular $[K(t) : K] = \infty$.

In Lean: `Polynomial.algEquivOfTranscendental` and `RatFunc.algEquivOfTranscendental`, with
`RatFunc.algEquivOfTranscendental_apply`, and the second part of `fext_degree_minpoly`. -/
@[book "prop:fext-transcendental"]
theorem fext_transcendental {t : L} (ht : Transcendental K t) :
    Nonempty (K[X] ≃ₐ[K] Algebra.adjoin K {t}) ∧
    (∃ e : RatFunc K ≃ₐ[K] K⟮t⟯,
      ∀ u : RatFunc K, (e u : L) = aeval t u.num / aeval t u.denom) ∧
    ¬ FiniteDimensional K K⟮t⟯ :=
  ⟨⟨Polynomial.algEquivOfTranscendental K t ht⟩,
    ⟨RatFunc.algEquivOfTranscendental t ht, RatFunc.algEquivOfTranscendental_apply t ht⟩,
    fun h => ht ((fext_degree_minpoly K L t).2.2 h)⟩

/-- **The minimal polynomial of an element as the minimal polynomial of an operator.** Let $L/K$
be a finite extension and $\alpha \in L$. Then $\alpha$ is algebraic over $K$, and the minimal
polynomial $m_{\mu_\alpha}$ of the operator $\mu_\alpha$ is $m_\alpha$. On $K(\alpha)$, with the
basis $1, \alpha, \dots, \alpha^{n-1}$, the matrix of $\mu_\alpha$ is the companion matrix
$C(m_\alpha)$, and its characteristic polynomial is $m_\alpha$.

In Lean: `IsIntegral.of_finite`, `minpoly.algHom_eq` for the injective map `Algebra.lmul`, and
`charpoly_leftMulMatrix` for the power basis of `K⟮α⟯`. Partial: The matrix of $\mu_\alpha$ is
not identified with the companion matrix of $m_\alpha$; only its characteristic polynomial is
stated. -/
@[book "prop:fext-operator-minpoly"]
theorem fext_operator_minpoly [FiniteDimensional K L] (α : L) :
    IsIntegral K α ∧ minpoly K (Algebra.lmul K L α) = minpoly K α ∧
    (Algebra.leftMulMatrix (IntermediateField.adjoin.powerBasis
      (IsIntegral.of_finite K α)).basis (AdjoinSimple.gen K α)).charpoly = minpoly K α := by
  refine ⟨IsIntegral.of_finite K α,
    minpoly.algHom_eq (Algebra.lmul K L) (Algebra.lmul_injective) α, ?_⟩
  have h := charpoly_leftMulMatrix (IntermediateField.adjoin.powerBasis (IsIntegral.of_finite K α))
  rw [IntermediateField.adjoin.powerBasis_gen] at h
  rw [h, minpoly_gen]

/-- **Field norm and field trace.** Let $L/K$ be a finite extension and $\beta \in L$. The field
norm of $\beta$ is $N_{L/K}(\beta) = \det \mu_\beta$, and the field trace of $\beta$ is
$\operatorname{Tr}_{L/K}(\beta) = \operatorname{tr} \mu_\beta$.

In Lean: the determinant and the trace of `Algebra.lmul K L β`, which are Mathlib's
`Algebra.norm K β` and `Algebra.trace K L β` by `fext_norm_trace` below. -/
@[book "def:fext-norm-trace"]
noncomputable def normBook (β : L) : K :=
  LinearMap.det (Algebra.lmul K L β)

/-- The field trace, the trace of multiplication by `β`. -/
@[book "def:fext-norm-trace"]
noncomputable def traceBook (β : L) : K :=
  LinearMap.trace K L (Algebra.lmul K L β)

/-- The norm and trace of the book are Mathlib's `Algebra.norm` and `Algebra.trace`. -/
theorem fext_norm_trace (β : L) :
    normBook K L β = Algebra.norm K β ∧ traceBook K L β = Algebra.trace K L β :=
  ⟨(Algebra.norm_apply K β).symm, (Algebra.trace_apply K β).symm⟩

/-- **Rules for the norm and the trace.** Let $L/K$ be a finite extension of degree $n$, let
$\beta, \gamma \in L$ and $c \in K$. (1) $N(\beta\gamma) = N(\beta)N(\gamma)$ and
$\operatorname{Tr}(\beta + \gamma) = \operatorname{Tr}(\beta) + \operatorname{Tr}(\gamma)$.
(2) $N(c) = c^n$ and $\operatorname{Tr}(c) = nc$. (3) $N(\beta) \neq 0$ exactly when
$\beta \neq 0$. (4) If $L = K(\alpha)$ and $m_\alpha = x^n + a_{n-1}x^{n-1} + \dots + a_0$, then
$N(\alpha) = (-1)^n a_0$ and $\operatorname{Tr}(\alpha) = -a_{n-1}$.

In Lean: `map_mul`, `map_add`, `Algebra.norm_algebraMap`, `Algebra.trace_algebraMap`,
`Algebra.norm_ne_zero_iff`, and for a power basis `pb` of `L`, the statement of $L = K(\alpha)$
with its basis of powers, `Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly` and
`PowerBasis.trace_gen_eq_nextCoeff_minpoly`. -/
@[book "prop:fext-norm-multiplicative"]
theorem fext_norm_multiplicative [FiniteDimensional K L] (β γ : L) (c : K) :
    Algebra.norm K (β * γ) = Algebra.norm K β * Algebra.norm K γ ∧
    Algebra.trace K L (β + γ) = Algebra.trace K L β + Algebra.trace K L γ ∧
    Algebra.norm K (algebraMap K L c) = c ^ finrank K L ∧
    Algebra.trace K L (algebraMap K L c) = finrank K L • c ∧
    (Algebra.norm K β ≠ 0 ↔ β ≠ 0) ∧
    ∀ pb : PowerBasis K L, Algebra.norm K pb.gen = (-1) ^ pb.dim * (minpoly K pb.gen).coeff 0 ∧
      Algebra.trace K L pb.gen = -(minpoly K pb.gen).nextCoeff :=
  ⟨map_mul _ _ _, map_add _ _ _, Algebra.norm_algebraMap c, Algebra.trace_algebraMap c,
    Algebra.norm_ne_zero_iff, fun pb => ⟨Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb,
      PowerBasis.trace_gen_eq_nextCoeff_minpoly pb⟩⟩

/-- **Degrees divide.** Let $L/K$ be a finite extension. (1) If $E$ is an intermediate field,
then $[E : K]$ divides $[L : K]$. (2) If $\alpha \in L$, then $\deg m_{\alpha, K}$ divides
$[L : K]$.

In Lean: the tower law `Module.finrank_mul_finrank`, and `minpoly.degree_dvd`. -/
@[book "cor:fext-degree-divides"]
theorem fext_degree_divides [FiniteDimensional K L] :
    (∀ E : IntermediateField K L, finrank K E ∣ finrank K L) ∧
    ∀ α : L, (minpoly K α).natDegree ∣ finrank K L :=
  ⟨fun E => Dvd.intro _ (Module.finrank_mul_finrank K E L),
    fun α => minpoly.degree_dvd (IsIntegral.of_finite K α)⟩

/-- **Compositum.** Let $E$ and $F$ be subfields of a field $L$. The compositum $EF$ is the
smallest subfield of $L$ that contains $E$ and $F$, the intersection of all such subfields.

In Lean: the intersection as written, which is the supremum `E ⊔ F` by `fext_compositum`. -/
@[book "def:fext-compositum"]
def CompositumBook (E F : Subfield L) : Subfield L :=
  sInf {M : Subfield L | E ≤ M ∧ F ≤ M}

/-- The compositum is the supremum in the lattice of subfields. -/
theorem fext_compositum (E F : Subfield L) : CompositumBook L E F = E ⊔ F :=
  le_antisymm (sInf_le ⟨le_sup_left, le_sup_right⟩) (le_sInf fun _ h => sup_le h.1 h.2)

/-- **A domain of finite dimension is a field.** Let $K$ be a field and $R$ an integral domain
that contains $K$ as a subring. If $R$ has finite dimension as a space over $K$, then $R$ is a
field.

In Lean: `isField_of_isIntegral_of_isField'`, since a finite algebra is integral. -/
@[book "lem:fext-domain-field"]
theorem fext_domain_field (R : Type*) [CommRing R] [IsDomain R] [Algebra K R]
    [FiniteDimensional K R] : IsField R :=
  isField_of_isIntegral_of_isField' (Field.toIsField K)

/-- **The degree of a compositum.** Let $E$ and $F$ be intermediate fields of $L/K$, with $E/K$
finite. Then (1) $[EF : F] \le [E : K]$, and so $[EF : K] \le [E : K] \cdot [F : K]$. (2) If
$[E : K]$ and $[F : K]$ are finite and coprime, then $[EF : K] = [E : K] \cdot [F : K]$.

In Lean: `IntermediateField.adjoin_rank_le_of_isAlgebraic_right` for the field $F(E) = EF$,
`IntermediateField.finrank_sup_le`, and the divisibility `finrank_dvd_of_le_right` for the
second part. -/
@[book "prop:fext-compositum-degree"]
theorem fext_compositum_degree (E F : IntermediateField K L) [FiniteDimensional K E] :
    Module.rank F (IntermediateField.adjoin F (E : Set L)) ≤ Module.rank K E ∧
    finrank K ↥(E ⊔ F) ≤ finrank K E * finrank K F ∧
    ((finrank K E).Coprime (finrank K F) → FiniteDimensional K F →
      finrank K ↥(E ⊔ F) = finrank K E * finrank K F) := by
  refine ⟨IntermediateField.adjoin_rank_le_of_isAlgebraic_right F E, finrank_sup_le E F,
    fun hc _ => le_antisymm (finrank_sup_le E F) ?_⟩
  have : FiniteDimensional K ↥(E ⊔ F) := inferInstance
  exact Nat.le_of_dvd finrank_pos (hc.mul_dvd_of_dvd_of_dvd
    (IntermediateField.finrank_dvd_of_le_right le_sup_left)
    (IntermediateField.finrank_dvd_of_le_right le_sup_right))

/-- **A finite extension is algebraic.** Let $L/K$ be a finite extension of degree $n$. Then
every $\alpha \in L$ is algebraic over $K$, and its degree divides $n$.

In Lean: `Algebra.IsAlgebraic.isAlgebraic` for the instance of a finite extension, and
`minpoly.degree_dvd`. -/
@[book "thm:fext-finite-algebraic"]
theorem fext_finite_algebraic [FiniteDimensional K L] (α : L) :
    IsAlgebraic K α ∧ (minpoly K α).natDegree ∣ finrank K L :=
  ⟨Algebra.IsAlgebraic.isAlgebraic α, minpoly.degree_dvd (IsIntegral.of_finite K α)⟩

/-- **Finite means finitely generated by algebraic elements.** An extension $L/K$ is finite
exactly when $L = K(\alpha_1, \dots, \alpha_r)$ for finitely many elements $\alpha_i$ that are
algebraic over $K$. In that case $[L : K] \le \prod_{i=1}^r \deg m_{\alpha_i, K}$.

In Lean: one way by `IntermediateField.finiteDimensional_adjoin`, the other with the finite set of
the elements of a basis. Partial: The bound of $[L : K]$ by the product of the degrees is left
out. -/
@[book "prop:fext-finite-generated"]
theorem fext_finite_generated :
    FiniteDimensional K L ↔
      ∃ s : Finset L, (∀ x ∈ s, IsAlgebraic K x) ∧
        IntermediateField.adjoin K (s : Set L) = ⊤ := by
  classical
  constructor
  · intro h
    let b := Module.finBasis K L
    refine ⟨Finset.univ.image b, fun x _ => Algebra.IsAlgebraic.isAlgebraic x, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span K (Set.range b) := b.mem_span x
    have hs : Submodule.span K (Set.range b) ≤
        (IntermediateField.adjoin K
          ((Finset.univ.image b : Finset L) : Set L)).toSubalgebra.toSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin K _ (by simp)
    exact hs hx
  · rintro ⟨s, hs, htop⟩
    have := IntermediateField.finiteDimensional_adjoin (K := K) (S := (s : Set L))
      fun x hx => (hs x hx).isIntegral
    rw [htop] at this
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

/-- **The algebraic elements form a subfield.** Let $L/K$ be an extension. The elements of $L$
that are algebraic over $K$ form an intermediate field of $L/K$. If $\alpha$ and $\beta$ are
algebraic of degrees $d$ and $e$, then $\alpha + \beta$, $\alpha - \beta$, $\alpha\beta$ and, for
$\beta \neq 0$, $\alpha/\beta$ are algebraic of degree at most $de$.

In Lean: Mathlib's intermediate field `algebraicClosure K L` and
`mem_algebraicClosure_iff`. Partial: The bound $de$ on the degrees of the sum, the difference, the
product and the quotient is left out. -/
@[book "thm:fext-algebraic-subfield"]
theorem fext_algebraic_subfield :
    ∃ E : IntermediateField K L, ∀ x : L, x ∈ E ↔ IsAlgebraic K x :=
  ⟨algebraicClosure K L, fun _ => mem_algebraicClosure_iff⟩

/-- **Algebraic over algebraic is algebraic.** Let $K \subseteq E \subseteq L$ be fields. Suppose
that every element of $E$ is algebraic over $K$, and that $\alpha \in L$ is algebraic over $E$.
Then $\alpha$ is algebraic over $K$.

In Lean: Mathlib's `IsAlgebraic.restrictScalars`. -/
@[book "thm:fext-algebraic-tower"]
theorem fext_algebraic_tower (E : Type*) [Field E] [Algebra K E] [Algebra E L]
    [IsScalarTower K E L] [Algebra.IsAlgebraic K E] {α : L} (h : IsAlgebraic E α) :
    IsAlgebraic K α :=
  h.restrictScalars K

end Math3.A5
