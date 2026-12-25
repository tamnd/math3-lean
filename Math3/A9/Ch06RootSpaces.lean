/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.Algebra.Lie.Weights.RootSystem
import Math3.Core

/-!
# A9 Chapter 6: Root space decomposition

The statements of Chapter 6 of A9 Lie Algebras. The book works over `ℂ` with a maximal toral
subalgebra `H` of a semisimple Lie algebra `L`. Mathlib works over a field `K` of characteristic
`0` with a Cartan subalgebra `H` of a Lie algebra `L` whose Killing form is nondegenerate
(`LieAlgebra.IsKilling K L`), and asks that `H` acts on `L` by triangularizable operators
(`LieModule.IsTriangularizable K H L`), which holds over `ℂ`. In this setting `H` is abelian and
acts on `L` by semisimple operators, so `H` is toral, and the Cartan subalgebras are exactly the
maximal toral subalgebras. The statements of the root space decomposition below are made in
Mathlib's setting.

Mathlib's root space `rootSpace H α` is the generalized weight space of `α`. Since every `ad h`
with `h ∈ H` is semisimple, it is the weight space `L_α` of the book. A root is a weight
`α : Weight K H L` with `α.IsNonZero`, and Mathlib's finite set of roots is `H.root`. The element
`t_α` of the book is `(cartanEquivDual H).symm α`.

The labelled statements that are not stated here have a reason in the handbook. The parts of the
statements that are not stated are named in the docstring of each declaration.
-/

namespace Math3.A9

open LieAlgebra LieModule LieAlgebra.IsKilling

universe u v w

section General

variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L]

/-- A toral subalgebra is a subalgebra `T` such that `ad x` is a semisimple operator on `L` for
every `x ∈ T`. -/
@[book "def:rtsp-toral"]
def RtspToral (T : LieSubalgebra K L) : Prop :=
  ∀ x ∈ T, Module.End.IsSemisimple (ad K L x)

/-- A function `μ : H → K` is a weight of the module `V` with respect to the subalgebra `H` when
the space `V_μ` of the `v` with `h v = μ(h) v` for all `h ∈ H` is not `0`.

In Lean: `V_μ` is Mathlib's `LieModule.weightSpace V μ`. -/
@[book "def:rtsp-weight"]
abbrev RtspIsWeight (H : LieSubalgebra K L) (V : Type w) [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] (μ : H → K) : Prop :=
  weightSpace V μ ≠ ⊥

/-- The weight space `V_μ = {v ∈ V : h v = μ(h) v for all h ∈ H}`.

In Lean: Mathlib's `LieModule.weightSpace V μ`. -/
@[book "def:rtsp-weight-space"]
abbrev rtspWeightSpace (H : LieSubalgebra K L) (V : Type w) [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] (μ : H → K) : LieSubmodule K H V :=
  weightSpace V μ

/-- **Proposition (weights add).** If `x ∈ L_α` and `v ∈ V_μ`, then `x v ∈ V_{μ + α}`.
For `V = L` this says `⁅L_α, L_β⁆ ⊆ L_{α + β}`.

Partial: That `x` acts as a nilpotent operator for `α ≠ 0`, and that `ad x` is then nilpotent, is
left out. -/
@[book "prop:rtsp-additive"]
theorem rtsp_additive (H : LieSubalgebra K L) (V : Type w) [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] {α μ : H → K} {x : L} {v : V}
    (hx : x ∈ weightSpace L α) (hv : v ∈ weightSpace V μ) :
    ⁅x, v⁆ ∈ weightSpace V (α + μ) := by
  rw [mem_weightSpace] at hx hv ⊢
  intro h
  have hx' : ⁅(h : L), x⁆ = α h • x := hx h
  have hv' : ⁅(h : L), v⁆ = μ h • v := hv h
  change ⁅(h : L), ⁅x, v⁆⁆ = (α + μ) h • ⁅x, v⁆
  rw [leibniz_lie, hx', hv', smul_lie, lie_smul, Pi.add_apply, add_smul]

/-- A Cartan subalgebra is a nilpotent subalgebra `H` with `N_L(H) = H`.

In Lean: Mathlib's class `LieSubalgebra.IsCartanSubalgebra`, whose fields are these two
conditions. -/
@[book "def:rtsp-cartan"]
abbrev RtspCartan (H : LieSubalgebra K L) : Prop :=
  H.IsCartanSubalgebra

end General

section Killing

variable {K : Type u} [Field K] [CharZero K] {L : Type v} [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

omit [CharZero K] in
/-- **Proposition (orthogonal weight spaces).** If `α + β ≠ 0`, then `κ(L_α, L_β) = 0`; and for each
`x ≠ 0` in `L_α` there is `y ∈ L_{-α}` with `κ(x, y) ≠ 0`.

In Lean: Mathlib's `LieAlgebra.killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero` and
`LieAlgebra.IsKilling.mem_ker_killingForm_of_mem_rootSpace_of_forall_rootSpace_neg`.

Partial: That `dim L_α = dim L_{-α}` is left out. The third part, that `κ` is nondegenerate on
`L_0 = H`, is a separate corollary of this chapter. -/
@[book "prop:rtsp-orthogonality"]
theorem rtsp_orthogonality :
    (∀ {α β : H → K} {x y : L}, x ∈ rootSpace H α → y ∈ rootSpace H β → α + β ≠ 0 →
      killingForm K L x y = 0) ∧
    ∀ {α : H → K} {x : L}, x ∈ rootSpace H α → x ≠ 0 →
      ∃ y ∈ rootSpace H (-α), killingForm K L x y ≠ 0 := by
  refine ⟨fun hx hy h => killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H hx hy h,
    fun {α x} hx hx0 => ?_⟩
  contrapose! hx0
  simpa using mem_ker_killingForm_of_mem_rootSpace_of_forall_rootSpace_neg K L H hx hx0

omit [CharZero K] [IsKilling K L] [IsTriangularizable K H L] in
/-- **Theorem (the centralizer of `H`).** The zero root space is `H`: every `x` on which all
`ad h` with `h ∈ H` act nilpotently lies in `H`. Since every `ad h` with `h ∈ H` is semisimple,
the zero root space is the centralizer `C_L(H)`.

In Lean: Mathlib's `LieAlgebra.rootSpace_zero_eq`. -/
@[book "thm:rtsp-centralizer"]
theorem rtsp_centralizer : rootSpace H 0 = H.toLieSubmodule :=
  rootSpace_zero_eq K L H

omit [CharZero K] [IsTriangularizable K H L] in
/-- **Corollary (the form on `H`).** The restriction of `κ` to `H` is nondegenerate, and for each
`λ ∈ H^*` there is exactly one `t_λ ∈ H` with `λ(h) = κ(t_λ, h)` for all `h ∈ H`. The map
`λ ↦ t_λ` is a linear isomorphism `H^* → H`.

In Lean: the restriction of `κ` to `H` is Mathlib's `LieModule.traceForm K H L`, by
`LieAlgebra.restrict_killingForm`. Its nondegeneracy is
`LieAlgebra.IsKilling.traceForm_cartan_nondegenerate`, and `λ ↦ t_λ` is the inverse of the linear
isomorphism `LieAlgebra.IsKilling.cartanEquivDual H`. -/
@[book "cor:rtsp-form-on-h"]
theorem rtsp_form_on_h :
    (traceForm K H L).Nondegenerate ∧
    (∀ l : Module.Dual K H, ∃! t : H, ∀ h : H, l h = traceForm K H L t h) ∧
    ∃ e : Module.Dual K H ≃ₗ[K] H,
      ∀ (l : Module.Dual K H) (h : H), l h = traceForm K H L (e l) h := by
  have key : ∀ (l : Module.Dual K H) (h : H),
      l h = traceForm K H L ((cartanEquivDual H).symm l) h := fun l h =>
    (LinearMap.BilinForm.apply_toDual_symm_apply
      (hB := traceForm_cartan_nondegenerate K L H) l h).symm
  refine ⟨traceForm_cartan_nondegenerate K L H,
    fun l => ⟨(cartanEquivDual H).symm l, key l, fun t ht => ?_⟩, (cartanEquivDual H).symm, key⟩
  · apply (cartanEquivDual H).injective
    rw [LinearEquiv.apply_symm_apply]
    refine LinearMap.ext fun h => ?_
    rw [cartanEquivDual_apply_apply]
    exact (ht h).symm

/-- The roots: the nonzero weights of the adjoint module with respect to `H`.

In Lean: Mathlib's finite set `H.root` of the weights `α : Weight K H L` with `α.IsNonZero`. -/
@[book "def:rtsp-root"]
noncomputable abbrev rtspRoots : Finset (Weight K H L) :=
  H.root

/-- The root space `L_α` of `α`.

In Lean: Mathlib's `rootSpace H α`. -/
@[book "def:rtsp-root-space"]
abbrev rtspRootSpace (α : H → K) : LieSubmodule K H L :=
  rootSpace H α

/-- **Proposition (the root space decomposition).** There are finitely many weights, and
`L = H ⊕ ⨁_{α ∈ Φ} L_α`: the sum is all of `L`, and the weight spaces are independent. Further
`⁅H, H⁆ = 0`, `⁅h, x⁆ = α(h) x` for `h ∈ H` and `x ∈ L_α`, `⁅L_α, L_β⁆ ⊆ L_{α + β}`, and
`κ(L_α, L_β) = 0` when `α + β ≠ 0`.

In Lean: Mathlib's `LieAlgebra.IsKilling.cartan_sup_iSup_rootSpace_eq_top`,
`LieModule.iSupIndep_genWeightSpace'`, `LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace` and
`LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace`.

Partial: The consequences of item 2, that `⁅L_α, L_{-α}⁆ ⊆ H` and that the bracket is `0` when
`α + β` is neither a root nor `0`, are left out, and so is `κ(H, L_α) = 0`. -/
@[book "prop:rtsp-decomposition"]
theorem rtsp_decomposition :
    Finite (Weight K H L) ∧
    H.toLieSubmodule ⊔ ⨆ α : Weight K H L, ⨆ (_ : α.IsNonZero), rootSpace H α = ⊤ ∧
    iSupIndep (fun α : Weight K H L => rootSpace H α) ∧
    IsLieAbelian H ∧
    (∀ {α : H → K} {x : L}, x ∈ rootSpace H α → ∀ h : H, ⁅h, x⁆ = α h • x) ∧
    (∀ {α β : H → K} {x y : L}, x ∈ rootSpace H α → y ∈ rootSpace H β →
      ⁅x, y⁆ ∈ rootSpace H (α + β)) ∧
    (∀ {α β : H → K} {x y : L}, x ∈ rootSpace H α → y ∈ rootSpace H β → α + β ≠ 0 →
      killingForm K L x y = 0) :=
  ⟨inferInstance, cartan_sup_iSup_rootSpace_eq_top (H := H), iSupIndep_genWeightSpace' K H L,
    inferInstance, fun hx h => lie_eq_smul_of_mem_rootSpace hx h,
    fun hx hy => lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy,
    fun hx hy h => killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H hx hy h⟩

/-- **Proposition (the Killing form on `H`).** For `h, h' ∈ H`,
`κ(h, h') = ∑_{α ∈ Φ} α(h) α(h')`. Each root space has dimension `1`, so this is the sum
`∑_{α ∈ Φ} dim(L_α) α(h) α(h')` of the book.

In Lean: Mathlib's `LieAlgebra.IsKilling.restrict_killingForm_eq_sum`. -/
@[book "prop:rtsp-form-sum"]
theorem rtsp_form_sum (h h' : H) :
    killingForm K L h h' = ∑ α ∈ H.root, α h * α h' := by
  refine (congrArg (fun B : LinearMap.BilinForm K H => B h h')
    (restrict_killingForm_eq_sum (H := H))).trans ?_
  simp

/-- **Lemma (first facts on roots).** The weights span `H^*`; if `α` is a root, so is `-α`; for
`x ∈ L_α` and `y ∈ L_{-α}`, `⁅x, y⁆ = κ(x, y) t_α`; and `α(t_α) ≠ 0` for a root `α`.

In Lean: Mathlib's `LieAlgebra.IsKilling.span_weight_eq_top`, `LieModule.Weight.IsNonZero.neg`,
`LieAlgebra.IsKilling.lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg` and
`LieAlgebra.IsKilling.root_apply_cartanEquivDual_symm_ne_zero`.

Partial: The equality `⁅L_α, L_{-α}⁆ = ℂ t_α` and the formula `α(t_α) = κ(t_α, t_α)`, which is
the corollary on the form on `H`, are left out. -/
@[book "lem:rtsp-root-facts"]
theorem rtsp_root_facts :
    Submodule.span K (Set.range (Weight.toLinear K H L)) = ⊤ ∧
    (∀ α : Weight K H L, α.IsNonZero →
      (-α).IsNonZero ∧ ((-α : Weight K H L) : H → K) = -(α : H → K)) ∧
    (∀ {α : Weight K H L} {e f : L}, e ∈ rootSpace H α → f ∈ rootSpace H (-α) →
      ⁅e, f⁆ = killingForm K L e f • ((cartanEquivDual H).symm α : L)) ∧
    ∀ α : Weight K H L, α.IsNonZero → α ((cartanEquivDual H).symm α) ≠ 0 :=
  ⟨span_weight_eq_top, fun _ hα => ⟨hα.neg, rfl⟩,
    fun he hf => lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg he hf,
    fun _ hα => root_apply_cartanEquivDual_symm_ne_zero hα⟩

/-- The coroot `h_α = 2 t_α / κ(t_α, t_α)` of a root `α`.

In Lean: Mathlib's `LieAlgebra.IsKilling.coroot α`, which is `2 (α(t_α))⁻¹ t_α`. -/
@[book "def:rtsp-coroot"]
noncomputable abbrev rtspCoroot (α : Weight K H L) : H :=
  coroot α

/-- **Theorem (the copy of `sl₂` of a root).** For a root `α` there are `e_α ≠ 0` in `L_α` and `f_α`
in `L_{-α}` such that `(h_α, e_α, f_α)` is an `sl₂`-triple.

In Lean: Mathlib's `LieAlgebra.IsKilling.exists_isSl2Triple_of_weight_isNonZero` and
`IsSl2Triple.h_eq_coroot`.

Partial: That each nonzero `e_α` in `L_α` has such an `f_α` is left out. It follows since `L_α` is a
line. -/
@[book "thm:rtsp-sl2-of-root"]
theorem rtsp_sl2_of_root {α : Weight K H L} (hα : α.IsNonZero) :
    ∃ e f : L, e ≠ 0 ∧ IsSl2Triple (coroot α : L) e f ∧ e ∈ rootSpace H α ∧
      f ∈ rootSpace H (-α) := by
  obtain ⟨h, e, f, ht, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero hα
  refine ⟨e, f, ht.e_ne_zero, ?_, he, hf⟩
  rwa [← ht.h_eq_coroot hα he hf]

/-- **Theorem (root spaces are lines).** For a root `α`, `dim L_α = 1`, and a root `β` that is a
multiple of `α` is `α` or `-α`.

In Lean: Mathlib's `LieAlgebra.IsKilling.finrank_rootSpace_eq_one` and
`LieAlgebra.IsKilling.eq_neg_or_eq_of_eq_smul`. -/
@[book "thm:rtsp-dim-one"]
theorem rtsp_dim_one (α : Weight K H L) (hα : α.IsNonZero) :
    Module.finrank K (rootSpace H α) = 1 ∧
    ∀ (β : Weight K H L) (c : K), β.IsNonZero → (β : H → K) = c • (α : H → K) →
      β = -α ∨ β = α :=
  ⟨finrank_rootSpace_eq_one α hα, fun β c hβ h => eq_neg_or_eq_of_eq_smul α β hβ c h⟩

/-- The root string of `β` along `α`: the roots of the form `β + i α` with `i ∈ ℤ`. -/
@[book "def:rtsp-string"]
def rtspString (α β : Weight K H L) : Set (Weight K H L) :=
  {γ | γ.IsNonZero ∧ ∃ i : ℤ, (γ : H → K) = (β : H → K) + i • (α : H → K)}

/-- **Proposition (strings have no gaps).** For a root `α` and a weight `β` there are `r, q ≥ 0`
such that `L_{β + i α} ≠ 0` exactly for `-r ≤ i ≤ q`, and `β(h_α) = r - q`. For `β ≠ ±α` the
weights `β + i α` are not `0`, so they are roots.

In Lean: `r` and `q` are Mathlib's `LieModule.chainBotCoeff α β` and `LieModule.chainTopCoeff α β`,
and the two parts are `LieAlgebra.IsKilling.rootSpace_zsmul_add_ne_bot_iff_mem` and
`LieAlgebra.IsKilling.apply_coroot_eq_cast`.

Partial: The third part, `⁅L_α, L_β⁆ = L_{α + β}`, is left out. -/
@[book "prop:rtsp-string"]
theorem rtsp_string (α β : Weight K H L) (hα : α.IsNonZero) :
    (∀ n : ℤ, rootSpace H (n • (α : H → K) + β) ≠ ⊥ ↔
      -(chainBotCoeff α β : ℤ) ≤ n ∧ n ≤ chainTopCoeff α β) ∧
    β (coroot α) = (chainBotCoeff α β - chainTopCoeff α β : ℤ) :=
  ⟨fun n => by rw [rootSpace_zsmul_add_ne_bot_iff_mem α β hα n, Finset.mem_Icc],
    apply_coroot_eq_cast α β⟩

/-- **Corollary (integers and reflected roots).** For roots `α` and `β`, `β(h_α)` is an integer,
and `β - β(h_α) α` is a root.

In Lean: Mathlib's `LieAlgebra.IsKilling.apply_coroot_eq_cast` and
`LieAlgebra.IsKilling.reflectRoot`. -/
@[book "cor:rtsp-reflection-closed"]
theorem rtsp_reflection_closed (α β : Weight K H L) (hβ : β.IsNonZero) :
    (∃ n : ℤ, β (coroot α) = n) ∧
    ∃ γ : Weight K H L, γ.IsNonZero ∧
      (γ : H → K) = (β : H → K) - β (coroot α) • (α : H → K) :=
  ⟨⟨_, apply_coroot_eq_cast α β⟩, reflectRoot α β, reflectRoot_isNonZero α β hβ, rfl⟩

end Killing

end Math3.A9
