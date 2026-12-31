/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F8.Ch06Closure
import Math3.F8.Ch04OrderedGroups

/-!
# F8 Chapter 6: the theory of the real closed ordered fields

* `rcfmOR`: the language `{0, 1, +, -, ·, <}` of the ordered rings. A commutative ring with a
  relation `<` is a structure for it, `rcfmStructure`.
* `rcfmRCF`: the axioms of the real closed ordered fields.
* The models are the real closed fields with their order, `rcfm_model` and `rcfm_of_model`.
-/

namespace Math3.F8

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

universe u v w

/-! ### The language -/

/-- The function symbols of the ordered rings. -/
inductive RcfmFunc : ℕ → Type
  | zero : RcfmFunc 0
  | one : RcfmFunc 0
  | neg : RcfmFunc 1
  | add : RcfmFunc 2
  | mul : RcfmFunc 2

/-- The only relation symbol of the ordered rings. -/
inductive RcfmRel : ℕ → Type
  | lt : RcfmRel 2

/-- The language `{0, 1, +, -, ·, <}` of the ordered rings. -/
def rcfmOR : Language.{0, 0} := ⟨RcfmFunc, RcfmRel⟩

/-- The symbol `0`. -/
def rcfmZero : rcfmOR.Functions 0 := RcfmFunc.zero

/-- The symbol `1`. -/
def rcfmOne : rcfmOR.Functions 0 := RcfmFunc.one

/-- The symbol `-`, with one argument. -/
def rcfmNeg : rcfmOR.Functions 1 := RcfmFunc.neg

/-- The symbol `+`. -/
def rcfmAdd : rcfmOR.Functions 2 := RcfmFunc.add

/-- The symbol `·`. -/
def rcfmMul : rcfmOR.Functions 2 := RcfmFunc.mul

/-- The symbol `<`. -/
def rcfmLt : rcfmOR.Relations 2 := RcfmRel.lt

/-- A commutative ring with a relation `<` is a structure for the language of the ordered rings. -/
instance rcfmStructure (R : Type w) [CommRing R] [LT R] : rcfmOR.Structure R where
  funMap {n} f x :=
    match n, (f : RcfmFunc n), x with
    | _, .zero, _ => 0
    | _, .one, _ => 1
    | _, .neg, x => -x 0
    | _, .add, x => x 0 + x 1
    | _, .mul, x => x 0 * x 1
  RelMap {n} r x :=
    match n, (r : RcfmRel n), x with
    | _, .lt, x => x 0 < x 1

section Terms

variable {α : Type v}

instance : Zero (rcfmOR.Term α) := ⟨Term.func rcfmZero ![]⟩

instance : One (rcfmOR.Term α) := ⟨Term.func rcfmOne ![]⟩

instance : Neg (rcfmOR.Term α) := ⟨fun t => rcfmNeg.apply₁ t⟩

instance : Add (rcfmOR.Term α) := ⟨fun s t => rcfmAdd.apply₂ s t⟩

instance : Mul (rcfmOR.Term α) := ⟨fun s t => rcfmMul.apply₂ s t⟩

/-- The formula `s < t`. -/
def rcfmLtT (s t : rcfmOR.Term α) : rcfmOR.Formula α := rcfmLt.formula₂ s t

/-- The term `tⁿ`. -/
def rcfmPowT (t : rcfmOR.Term α) : ℕ → rcfmOR.Term α
  | 0 => 1
  | n + 1 => rcfmPowT t n * t

/-- The term `c₀ + c₁ t + … + cₙ₋₁ tⁿ⁻¹`. -/
def rcfmSumT (c : ℕ → rcfmOR.Term α) (t : rcfmOR.Term α) : ℕ → rcfmOR.Term α
  | 0 => 0
  | n + 1 => rcfmSumT c t n + c n * rcfmPowT t n

/-- The term `xⁿ + cₙ₋₁ xⁿ⁻¹ + … + c₀` in the variables `c₀, …, cₙ₋₁` and `x`. -/
def rcfmMonicT (n : ℕ) : rcfmOR.Term (Fin n ⊕ Fin 1) :=
  rcfmSumT (fun i => if h : i < n then Term.var (Sum.inl ⟨i, h⟩) else 0) (Term.var (Sum.inr 0)) n +
    rcfmPowT (Term.var (Sum.inr 0)) n

variable {R : Type w} [CommRing R] [LT R] (x : α → R)

theorem rcfm_realize_zero : (0 : rcfmOR.Term α).realize x = 0 := rfl

theorem rcfm_realize_one : (1 : rcfmOR.Term α).realize x = 1 := rfl

theorem rcfm_realize_neg (t : rcfmOR.Term α) : (-t).realize x = -t.realize x :=
  Term.realize_functions_apply₁.trans rfl

theorem rcfm_realize_add (s t : rcfmOR.Term α) :
    (s + t).realize x = s.realize x + t.realize x :=
  Term.realize_functions_apply₂.trans rfl

theorem rcfm_realize_mul (s t : rcfmOR.Term α) :
    (s * t).realize x = s.realize x * t.realize x :=
  Term.realize_functions_apply₂.trans rfl

theorem rcfm_realize_lt (s t : rcfmOR.Term α) :
    (rcfmLtT s t).Realize x ↔ s.realize x < t.realize x :=
  Formula.realize_rel₂.trans Iff.rfl

theorem rcfm_realize_pow (t : rcfmOR.Term α) (n : ℕ) :
    (rcfmPowT t n).realize x = t.realize x ^ n := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [rcfmPowT, rcfm_realize_mul, ih, pow_succ]

theorem rcfm_realize_sum (c : ℕ → rcfmOR.Term α) (t : rcfmOR.Term α) (n : ℕ) :
    (rcfmSumT c t n).realize x =
      ∑ i ∈ Finset.range n, (c i).realize x * t.realize x ^ i := by
  induction n with
  | zero => rw [Finset.range_zero, Finset.sum_empty]; rfl
  | succ n ih =>
    rw [rcfmSumT, rcfm_realize_add, rcfm_realize_mul, rcfm_realize_pow, ih, Finset.sum_range_succ]

theorem rcfm_realize_monic {n : ℕ} (c : Fin n → R) (y : Fin 1 → R) :
    (rcfmMonicT n).realize (Sum.elim c y) = ∑ i : Fin n, c i * y 0 ^ (i : ℕ) + y 0 ^ n := by
  rw [rcfmMonicT, rcfm_realize_add, rcfm_realize_sum, rcfm_realize_pow, Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dite_eq_left i.2]
  rfl

end Terms

/-! ### The axioms -/

/-- One of the three variables of the axioms. -/
abbrev rcfmX (i : Fin 3) : rcfmOR.Term (Fin 3) := Term.var i

/-- The variable `x` after a quantifier `∃ x`. -/
abbrev rcfmY : rcfmOR.Term (Fin 3 ⊕ Fin 1) := Term.var (Sum.inr 0)

/-- The first variable before a quantifier `∃ x`. -/
abbrev rcfmA : rcfmOR.Term (Fin 3 ⊕ Fin 1) := Term.var (Sum.inl 0)

/-- The axioms of the real closed ordered fields after the axioms of the ordered abelian groups. The
last two are the two axioms on roots. -/
inductive RcfmAxiom : rcfmOR.Sentence → Prop
  | neg_add : RcfmAxiom (mstrAll ((-rcfmX 0 + rcfmX 0).equal 0))
  | mul_assoc : RcfmAxiom (mstrAll
      ((rcfmX 0 * rcfmX 1 * rcfmX 2).equal (rcfmX 0 * (rcfmX 1 * rcfmX 2))))
  | mul_comm : RcfmAxiom (mstrAll ((rcfmX 0 * rcfmX 1).equal (rcfmX 1 * rcfmX 0)))
  | one_mul : RcfmAxiom (mstrAll ((1 * rcfmX 0).equal (rcfmX 0)))
  | mul_add : RcfmAxiom (mstrAll
      ((rcfmX 0 * (rcfmX 1 + rcfmX 2)).equal (rcfmX 0 * rcfmX 1 + rcfmX 0 * rcfmX 2)))
  | inv : RcfmAxiom (mstrAll (Formula.iExs (Fin 1)
      (rcfmA.equal 0 ⊔ (rcfmA * rcfmY).equal 1)))
  | zero_ne_one : RcfmAxiom (mstrAll ((0 : rcfmOR.Term (Fin 3)).equal 1).not)
  | mul_pos : RcfmAxiom (mstrAll ((rcfmLtT 0 (rcfmX 0)).imp
      ((rcfmLtT 0 (rcfmX 1)).imp (rcfmLtT 0 (rcfmX 0 * rcfmX 1)))))
  | sqrt : RcfmAxiom (mstrAll (Formula.iExs (Fin 1)
      ((rcfmLtT rcfmA 0 ⊔ rcfmA.equal 0) ⊔ (rcfmY * rcfmY).equal rcfmA)))
  | root (n : ℕ) (hn : Odd n) : RcfmAxiom (mstrAll (Formula.iExs (Fin 1)
      ((rcfmMonicT n).equal 0)))

/-- The theory `RCF` of the real closed ordered fields: the axioms of the ordered fields, the axiom
`∀ a, ∃ x, (a ≤ 0 ∨ x² = a)`, and for each odd `n` the axiom that each monic polynomial of degree
`n` has a root. -/
def rcfmRCF : rcfmOR.Theory :=
  qelmOagAxioms rcfmZero rcfmAdd rcfmLt ∪ {σ | RcfmAxiom σ}

theorem rcfm_compat (R : Type w) [CommRing R] [LinearOrder R] :
    QelmOagCompat rcfmZero rcfmAdd rcfmLt R :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl⟩

/-- A real closed field with its order is a model of `RCF`. -/
theorem rcfm_model (R : Type w) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [IsRealClosed R] : R ⊨ rcfmRCF := by
  refine Theory.model_union_iff.2 ⟨(rcfm_compat R).model, (Theory.model_iff _).2 ?_⟩
  rintro φ (hφ : RcfmAxiom φ)
  cases hφ <;> refine (mstr_realize_all R _).2 fun x => ?_
  · refine Formula.realize_equal.2 ?_
    rw [rcfm_realize_add, rcfm_realize_neg, neg_add_cancel]
    rfl
  · refine Formula.realize_equal.2 ?_
    rw [rcfm_realize_mul, rcfm_realize_mul, rcfm_realize_mul, rcfm_realize_mul, mul_assoc]
  · refine Formula.realize_equal.2 ?_
    rw [rcfm_realize_mul, rcfm_realize_mul, mul_comm]
  · refine Formula.realize_equal.2 ?_
    rw [rcfm_realize_mul, rcfm_realize_one, one_mul]
  · refine Formula.realize_equal.2 ?_
    rw [rcfm_realize_mul, rcfm_realize_add, rcfm_realize_add, rcfm_realize_mul, rcfm_realize_mul,
      mul_add]
  · refine Formula.realize_iExs.2 ⟨fun _ => (x 0)⁻¹, Formula.realize_sup.2 ?_⟩
    by_cases h : x 0 = 0
    · exact Or.inl (Formula.realize_equal.2 h)
    · refine Or.inr (Formula.realize_equal.2 ?_)
      rw [rcfm_realize_mul, rcfm_realize_one]
      exact mul_inv_cancel₀ h
  · exact Formula.realize_not.2 fun h => zero_ne_one (α := R) (Formula.realize_equal.1 h)
  · refine Formula.realize_imp.2 fun h1 => Formula.realize_imp.2 fun h2 => ?_
    rw [rcfm_realize_lt, rcfm_realize_mul]
    exact mul_pos ((rcfm_realize_lt _ _ _).1 h1) ((rcfm_realize_lt _ _ _).1 h2)
  · rcases lt_or_ge (x 0) 0 with h | h
    · refine Formula.realize_iExs.2 ⟨fun _ => 0, Formula.realize_sup.2 (Or.inl
        (Formula.realize_sup.2 (Or.inl ((rcfm_realize_lt _ _ _).2 h))))⟩
    · obtain ⟨r, hr⟩ := IsRealClosed.nonneg_iff_isSquare.1 h
      refine Formula.realize_iExs.2 ⟨fun _ => r, Formula.realize_sup.2 (Or.inr
        (Formula.realize_equal.2 ?_))⟩
      rw [rcfm_realize_mul]
      exact hr.symm
  · rename_i n hn
    let q : Polynomial R := ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X ^ (i : ℕ)
    have hq : q.degree < n := by
      refine (Polynomial.degree_sum_fin_lt x)
    have hd : (Polynomial.X ^ n + q).natDegree = n := by
      rw [Polynomial.natDegree_eq_of_degree_eq_some]
      rw [Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
      rwa [Polynomial.degree_X_pow]
    obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree
      (f := Polynomial.X ^ n + q) (by rwa [hd])
    refine Formula.realize_iExs.2 ⟨fun _ => r, Formula.realize_equal.2 ?_⟩
    rw [rcfm_realize_monic, rcfm_realize_zero, ← hr, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_finsetSum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- An ordered field that is a model of `RCF` is real closed. -/
theorem rcfm_isRealClosed_of_model {R : Type w} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (h : R ⊨ rcfmRCF) : IsRealClosed R := by
  have law : ∀ {φ}, RcfmAxiom φ → R ⊨ φ := fun {φ} hφ => (Theory.model_iff _).1 h φ (Or.inr hφ)
  refine IsRealClosed.of_linearOrderedField (fun {a} ha => ?_) (fun {f} hf => ?_)
  · obtain ⟨y, hy⟩ := Formula.realize_iExs.1 ((mstr_realize_all R _).1 (law .sqrt) fun _ => a)
    rcases Formula.realize_sup.1 hy with h1 | h1
    · rcases Formula.realize_sup.1 h1 with h2 | h2
      · exact absurd ((rcfm_realize_lt _ _ _).1 h2) (not_lt.2 ha)
      · have h3 : a = 0 := Formula.realize_equal.1 h2
        exact ⟨0, by rw [h3, mul_zero]⟩
    · have h2 := Formula.realize_equal.1 h1
      rw [rcfm_realize_mul] at h2
      exact ⟨y 0, h2.symm⟩
  · have hl : f.leadingCoeff ≠ 0 := by
      intro h1
      rw [Polynomial.leadingCoeff_eq_zero.1 h1, Polynomial.natDegree_zero] at hf
      exact absurd hf (by decide)
    obtain ⟨y, hy⟩ := Formula.realize_iExs.1 ((mstr_realize_all R _).1
      (law (.root f.natDegree hf)) fun i => f.coeff i / f.leadingCoeff)
    have h1 := Formula.realize_equal.1 hy
    rw [rcfm_realize_monic, rcfm_realize_zero] at h1
    refine ⟨y 0, ?_⟩
    have h2 : f.eval (y 0) = f.leadingCoeff *
        (∑ i : Fin f.natDegree, f.coeff i / f.leadingCoeff * y 0 ^ (i : ℕ) +
          y 0 ^ f.natDegree) := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Finset.sum_range, mul_add,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, mul_div_cancel₀ _ hl]
    rw [Polynomial.IsRoot.def, h2, h1, mul_zero]

/-- A model of `RCF` is a real closed field with its order, and the symbols have the meaning from
the field and the order. -/
theorem rcfm_of_model {M : Type w} [S : rcfmOR.Structure M] (h : M ⊨ rcfmRCF) :
    ∃ (_ : Field M) (_ : LinearOrder M), IsStrictOrderedRing M ∧ IsRealClosed M ∧
      S = rcfmStructure M := by
  classical
  obtain ⟨G, W, hG, hc⟩ := qelm_oag_model (h.mono Set.subset_union_left)
  have law : ∀ {φ : rcfmOR.Formula (Fin 3)}, RcfmAxiom (mstrAll φ) →
      ∀ x : Fin 3 → M, φ.Realize x := fun {φ} hφ =>
    (mstr_realize_all M φ).1 ((Theory.model_iff _).1 h _ (Or.inr hφ))
  let P : M → M → M := fun x y => funMap rcfmMul ![x, y]
  let I : M := funMap rcfmOne ![]
  let N : M → M := fun x => funMap rcfmNeg ![x]
  have hA : ∀ {α : Type} (s t : rcfmOR.Term α) (v : α → M),
      (s + t).realize v = s.realize v + t.realize v := fun s t v =>
    Term.realize_functions_apply₂.trans (hc.add _)
  have hP : ∀ {α : Type} (s t : rcfmOR.Term α) (v : α → M),
      (s * t).realize v = P (s.realize v) (t.realize v) := fun s t v =>
    Term.realize_functions_apply₂
  have hN : ∀ {α : Type} (t : rcfmOR.Term α) (v : α → M),
      (-t).realize v = N (t.realize v) := fun t v => Term.realize_functions_apply₁
  have hZ : ∀ {α : Type} (v : α → M), (0 : rcfmOR.Term α).realize v = 0 := fun v => hc.zero _
  have hI : ∀ {α : Type} (v : α → M), (1 : rcfmOR.Term α).realize v = I := fun v =>
    congrArg (funMap rcfmOne) (Subsingleton.elim _ _)
  have hL : ∀ {α : Type} (s t : rcfmOR.Term α) (v : α → M),
      (rcfmLtT s t).Realize v ↔ s.realize v < t.realize v := fun s t v =>
    Formula.realize_rel₂.trans (hc.lt _)
  have assoc : ∀ x y t, P (P x y) t = P x (P y t) := fun x y t => by
    have h1 := Formula.realize_equal.1 (law .mul_assoc ![x, y, t])
    rw [hP, hP, hP, hP] at h1
    exact h1
  have comm : ∀ x y, P x y = P y x := fun x y => by
    have h1 := Formula.realize_equal.1 (law .mul_comm ![x, y, y])
    rw [hP, hP] at h1
    exact h1
  have onem : ∀ x, P I x = x := fun x => by
    have h1 := Formula.realize_equal.1 (law .one_mul ![x, x, x])
    rw [hP, hI] at h1
    exact h1
  have dist : ∀ x y t, P x (y + t) = P x y + P x t := fun x y t => by
    have h1 := Formula.realize_equal.1 (law .mul_add ![x, y, t])
    rw [hP, hA, hA, hP, hP] at h1
    exact h1
  have neg : ∀ x, N x = -x := fun x => by
    have h1 := Formula.realize_equal.1 (law .neg_add ![x, x, x])
    rw [hA, hN, hZ] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have inv : ∀ x : M, ∃ y, x = 0 ∨ P x y = I := fun x => by
    obtain ⟨y, hy⟩ := Formula.realize_iExs.1 (law .inv ![x, x, x])
    rcases Formula.realize_sup.1 hy with h1 | h1
    · have h2 := Formula.realize_equal.1 h1
      rw [hZ] at h2
      exact ⟨y 0, Or.inl h2⟩
    · have h2 := Formula.realize_equal.1 h1
      rw [hP, hI] at h2
      exact ⟨y 0, Or.inr h2⟩
  have ne : (0 : M) ≠ I := fun h1 =>
    Formula.realize_not.1 (law .zero_ne_one fun _ => 0)
      (Formula.realize_equal.2 (by rw [hZ, hI]; exact h1))
  have pos : ∀ x y : M, 0 < x → 0 < y → 0 < P x y := fun x y h1 h2 => by
    have h3 := (hL _ _ _).1 (Formula.realize_imp.1 (Formula.realize_imp.1 (law .mul_pos ![x, y, y])
      ((hL _ _ _).2 (by rw [hZ]; exact h1))) ((hL _ _ _).2 (by rw [hZ]; exact h2)))
    rw [hZ, hP] at h3
    exact h3
  have mz : ∀ x, P x 0 = 0 := fun x => by
    have h1 := dist x 0 0
    rw [add_zero] at h1
    exact left_eq_add.1 h1
  choose J hJ using inv
  let F₀ : CommRing M :=
    { G with
      mul := P
      one := I
      mul_assoc := assoc
      mul_comm := comm
      one_mul := onem
      mul_one := fun x => (comm x I).trans (onem x)
      left_distrib := dist
      right_distrib := fun x y t => by
        change P (x + y) t = P x t + P y t
        rw [comm, dist, comm t x, comm t y]
      zero_mul := fun x => (comm 0 x).trans (mz x)
      mul_zero := mz }
  let F : Field M :=
    { F₀ with
      inv := fun x => if x = 0 then 0 else J x
      exists_pair_ne := ⟨0, I, ne⟩
      mul_inv_cancel := fun x hx => by
        change P x (if x = 0 then 0 else J x) = I
        rw [ite_eq_right hx]
        exact (hJ x).resolve_left hx
      inv_zero := ite_eq_left rfl
      nnqsmul := _
      nnqsmul_def := fun _ _ => rfl
      qsmul := _
      qsmul_def := fun _ _ => rfl }
  have h01 : ZeroLEOneClass M := by
    refine ⟨not_lt.1 fun h1 => ?_⟩
    have h2 : (0 : M) < -1 := neg_pos.2 h1
    have h3 : (0 : M) < -1 * -1 := pos _ _ h2 h2
    rw [neg_mul_neg, one_mul] at h3
    exact lt_asymm h1 h3
  have hR : IsStrictOrderedRing M := IsStrictOrderedRing.of_mul_pos pos
  have hS : S = rcfmStructure M := by
    have two : ∀ x : Fin 2 → M, x = ![x 0, x 1] := fun x => funext fun i => by
      fin_cases i <;> rfl
    have one : ∀ x : Fin 1 → M, x = ![x 0] := fun x => funext fun i => by
      fin_cases i; rfl
    refine Structure.ext ?_ ?_
    · funext n f x
      cases f with
      | zero => exact hc.zero x
      | one => exact congrArg (funMap rcfmOne) (Subsingleton.elim _ _)
      | neg => exact (congrArg (funMap rcfmNeg) (one x)).trans (neg (x 0))
      | add => exact hc.add x
      | mul => exact congrArg (funMap rcfmMul) (two x)
    · funext n r x
      cases r with
      | lt => exact propext (hc.lt x)
  have h' : @Theory.Model rcfmOR M (rcfmStructure M) rcfmRCF := by
    rw [← hS]
    exact h
  exact ⟨F, W, hR, rcfm_isRealClosed_of_model h', hS⟩

end Math3.F8
