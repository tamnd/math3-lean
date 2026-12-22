/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.F7.Ch05SystemF

/-!
# F7 Chapter 6: Girard's normalization theorem

The statements of Chapter 6 of F7 Type Theory.

The terms are the pure terms `DbUlc` of Chapter 1 with β-reduction `BetaUlc`, and SN is
`SNUlc`. A set of terms is a predicate `DbUlc → Prop`; a candidate is `CandidateGirsn R`, the
arrow `R → S` is `ArrowGirsn R S` and `N₀` is `N0Girsn`. A valuation is a map
`ρ : ℕ → DbUlc → Prop` on the type indices of Chapter 5, with each `ρ i` a candidate, and the
interpretation `⟦A⟧ρ` is `InterpGirsn A ρ`. Its clause for `∀X.A` quantifies over all
predicates that are candidates, and it is a `Prop` again, by the impredicativity of `Prop`.
Typing in the style of Curry is `HasTypeCuSysf` of Chapter 5, and typing in the style of Church
is `HasTypeSysf`, with the erasure `eraseSysf`.

The namespace `Girsn` holds the code of the section on candidates in Lean, for any type of
terms with a reduction and a predicate of neutral terms.

The consistency theorem `thm:girsn-consistency` is stated for the terms of System F; its
consequence for second-order propositional logic is not stated.

These statements are not stated here: `thm:girsn-unprovable`, `thm:girsn-representable` and
`prop:girsn-ackermann`.
-/

namespace Math3.F7

open Relation

/-! ### Erasure -/

/-- The number of type abstractions `Λ` in a term in the style of Church. -/
def tlamCountGirsn : TmSysf → ℕ
  | .idx _ => 0
  | .lam _ M => tlamCountGirsn M
  | .app M N => tlamCountGirsn M + tlamCountGirsn N
  | .tlam M => tlamCountGirsn M + 1
  | .tapp M _ => tlamCountGirsn M

theorem tlamCountGirsn_sbTyTmSysf (σ : ℕ → TySysf) (M : TmSysf) :
    tlamCountGirsn (sbTyTmSysf σ M) = tlamCountGirsn M := by
  induction M generalizing σ <;> simp only [sbTyTmSysf, tlamCountGirsn, *]

theorem eraseSysf_renTmSysf (ρ : ℕ → ℕ) (M : TmSysf) :
    eraseSysf (renTmSysf ρ M) = renUlc ρ (eraseSysf M) := by
  induction M generalizing ρ <;> simp only [renTmSysf, eraseSysf, renUlc, *]

theorem eraseSysf_sbTyTmSysf (σ : ℕ → TySysf) (M : TmSysf) :
    eraseSysf (sbTyTmSysf σ M) = eraseSysf M := by
  induction M generalizing σ <;> simp only [sbTyTmSysf, eraseSysf, *]

theorem eraseSysf_sbTmSysf (σ : ℕ → TmSysf) (M : TmSysf) :
    eraseSysf (sbTmSysf σ M) = sbUlc (fun i => eraseSysf (σ i)) (eraseSysf M) := by
  induction M generalizing σ with
  | idx _ => rfl
  | lam A M ih =>
    have e : (fun i => eraseSysf (upTmSysf σ i)) = upUlc fun i => eraseSysf (σ i) := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact eraseSysf_renTmSysf _ _
    simp only [sbTmSysf, eraseSysf, sbUlc]
    rw [ih, e]
  | app M N ihM ihN => simp only [sbTmSysf, eraseSysf, sbUlc, ihM, ihN]
  | tlam M ih => simp only [sbTmSysf, eraseSysf, ih, shiftTyTmSysf, eraseSysf_sbTyTmSysf]
  | tapp M B ih => simp only [sbTmSysf, eraseSysf, ih]

theorem eraseStepGirsn {M M' : TmSysf} (h : BetaSysf M M') :
    BetaUlc (eraseSysf M) (eraseSysf M') ∨
      (eraseSysf M' = eraseSysf M ∧ tlamCountGirsn M' < tlamCountGirsn M) := by
  induction h with
  | beta A M N =>
    left
    change BetaUlc (.app (.lam (eraseSysf M)) (eraseSysf N)) _
    refine betaUlc_of_eq ?_
    rw [eraseSysf_sbTmSysf]
    congr 1
    funext i
    cases i <;> rfl
  | tbeta M B =>
    right
    refine ⟨eraseSysf_sbTyTmSysf _ _, ?_⟩
    change tlamCountGirsn (sbTyTmSysf _ M) < tlamCountGirsn M + 1
    rw [tlamCountGirsn_sbTyTmSysf]
    omega
  | appL N _ ih =>
    rcases ih with h | ⟨e, hlt⟩
    · exact .inl (.appL _ h)
    · refine .inr ⟨by simp only [eraseSysf, e], ?_⟩
      simp only [tlamCountGirsn]
      omega
  | appR M _ ih =>
    rcases ih with h | ⟨e, hlt⟩
    · exact .inl (.appR _ h)
    · refine .inr ⟨by simp only [eraseSysf, e], ?_⟩
      simp only [tlamCountGirsn]
      omega
  | lam A _ ih =>
    rcases ih with h | ⟨e, hlt⟩
    · exact .inl (.lam h)
    · exact .inr ⟨by simp only [eraseSysf, e], hlt⟩
  | tlam _ ih =>
    rcases ih with h | ⟨e, hlt⟩
    · exact .inl h
    · refine .inr ⟨e, ?_⟩
      simp only [tlamCountGirsn]
      omega
  | tappL B _ ih =>
    rcases ih with h | ⟨e, hlt⟩
    · exact .inl h
    · exact .inr ⟨e, hlt⟩

theorem snSysf_of_acc {M : TmSysf} (h : Acc (flip BetaSysf) M) : SNSysf M := by
  induction h with
  | intro M _ ih =>
    rintro ⟨f, h0, hf⟩
    subst h0
    exact ih (f 1) (hf 0) ⟨fun n => f (n + 1), rfl, fun n => hf (n + 1)⟩

/-- **Lemma (erasure and strong normalization).** Let `M` be a term of System F in the style of
Church. If `|M|` is strongly normalizing, then so is `M`.

In Lean: `|M|` is `eraseSysf M`. A `β∀`-step leaves the erasure unchanged and removes one `Λ`, and
the other steps are steps of the erasure. -/
@[book "lem:girsn-erasure"]
theorem erasureGirsn {M : TmSysf} (h : SNUlc (eraseSysf M)) : SNSysf M := by
  refine snSysf_of_acc ?_
  have key : ∀ E, Acc (flip BetaUlc) E → ∀ k (M : TmSysf), tlamCountGirsn M = k →
      eraseSysf M = E → Acc (flip BetaSysf) M := by
    intro E hE
    induction hE with
    | intro E _ ihE =>
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ihk =>
        intro M hk hM
        refine Acc.intro M fun M' hb => ?_
        rcases eraseStepGirsn hb with h | ⟨e, hlt⟩
        · exact ihE (eraseSysf M') (by rw [← hM]; exact h) _ M' rfl rfl
        · exact ihk _ (by omega) M' rfl (e.trans hM)
  exact key _ (acc_of_snUlc h) _ M rfl rfl

/-! ### Reducibility candidates -/

/-- **Definition (neutral term).** A neutral term is a term that is not an abstraction: a
variable or an application. -/
@[book "def:girsn-neutral"]
def NeutralGirsn (M : DbUlc) : Prop :=
  ∀ P, M ≠ .lam P

/-- **Definition (reducibility candidate).** A reducibility candidate is a set `R` of terms with
three properties: (CR1) `R ⊆ SN`; (CR2) if `M ∈ R` and `M →_β M'`, then `M' ∈ R`; (CR3) if `M`
is neutral and every `M'` with `M →_β M'` is in `R`, then `M ∈ R`.

In Lean: a set of pure terms is a predicate `R : DbUlc → Prop`, and the set `𝒞` of all
candidates is the predicate `CandidateGirsn` on such predicates. -/
@[book "def:girsn-candidate"]
structure CandidateGirsn (R : DbUlc → Prop) : Prop where
  cr1 : ∀ M, R M → SNUlc M
  cr2 : ∀ M M', R M → BetaUlc M M' → R M'
  cr3 : ∀ M, NeutralGirsn M → (∀ M', BetaUlc M M' → R M') → R M

/-- Every candidate contains the variables: a variable is neutral and has no reduct. -/
theorem idxCandidateGirsn {R : DbUlc → Prop} (hR : CandidateGirsn R) (i : ℕ) : R (.idx i) :=
  hR.cr3 _ (fun _ e => nomatch e) fun _ h => nomatch h

theorem snCandidateGirsn : CandidateGirsn SNUlc where
  cr1 _ h := h
  cr2 _ _ h hb := snUlc_of_acc ((acc_of_snUlc h).inv hb)
  cr3 M _ h := snUlc_of_acc (Acc.intro M fun M' hb => acc_of_snUlc (h M' hb))

/-- **Proposition (SN is a candidate).** The set SN is a candidate, and it contains every
candidate. -/
@[book "prop:girsn-sn-candidate"]
theorem snCandidatePropGirsn :
    CandidateGirsn SNUlc ∧ ∀ R, CandidateGirsn R → ∀ M, R M → SNUlc M :=
  ⟨snCandidateGirsn, fun _ hR => hR.cr1⟩

/-- The arrow `R → S` of two sets of terms: the terms `M` with `M N ∈ S` for every `N ∈ R`. -/
def ArrowGirsn (R S : DbUlc → Prop) (M : DbUlc) : Prop :=
  ∀ N, R N → S (.app M N)

/-- **Proposition (arrow of candidates).** If `R` and `S` are candidates, then so is `R → S`.

In Lean: `R → S` is `ArrowGirsn R S`, the set of the terms `M` with `M N ∈ S` for every
`N ∈ R`. -/
@[book "prop:girsn-arrow"]
theorem arrowGirsn {R S : DbUlc → Prop} (hR : CandidateGirsn R) (hS : CandidateGirsn S) :
    CandidateGirsn (ArrowGirsn R S) where
  cr1 _ hM := snUlc_of_app (hS.cr1 _ (hM _ (idxCandidateGirsn hR 0)))
  cr2 _ _ hM hb N hN := hS.cr2 _ _ (hM N hN) (.appL N hb)
  cr3 M hne hred N hN := by
    have hacc := acc_of_snUlc (hR.cr1 N hN)
    induction hacc with
    | intro N _ ih =>
      refine hS.cr3 _ (fun _ h => nomatch h) fun Q hb => ?_
      rcases betaUlc_app_inv hb with ⟨P, hP, rfl⟩ | ⟨M', hM', rfl⟩ | ⟨N', hN', rfl⟩
      · exact absurd hP (hne P)
      · exact hred M' hM' N hN
      · exact ih N' hN' (hR.cr2 N N' hN hN')

/-- **Proposition (intersections of candidates).** The intersection of a nonempty family of
candidates is a candidate.

In Lean: the family is `F : ι → DbUlc → Prop` with `ι` nonempty. -/
@[book "prop:girsn-forall"]
theorem interGirsn {ι : Type*} [Nonempty ι] (F : ι → DbUlc → Prop)
    (hF : ∀ i, CandidateGirsn (F i)) : CandidateGirsn fun M => ∀ i, F i M where
  cr1 M h := ‹Nonempty ι›.elim fun i => (hF i).cr1 M (h i)
  cr2 M M' h hb i := (hF i).cr2 M M' (h i) hb
  cr3 M hn h i := (hF i).cr3 M hn fun M' hb => h M' hb i

/-- The set `N₀` of the terms `M ∈ SN` such that no reduction of `M` ends in an abstraction. -/
def N0Girsn (M : DbUlc) : Prop :=
  SNUlc M ∧ ∀ N, ReflTransGen BetaUlc M N → NeutralGirsn N

theorem n0CandidateGirsn : CandidateGirsn N0Girsn where
  cr1 _ h := h.1
  cr2 M M' h hb := ⟨snCandidateGirsn.cr2 M M' h.1 hb, fun N hN => h.2 N (.head hb hN)⟩
  cr3 M hn h := by
    refine ⟨snCandidateGirsn.cr3 M hn fun M' hb => (h M' hb).1, fun N hN => ?_⟩
    rcases ReflTransGen.cases_head hN with rfl | ⟨M', hb, hrest⟩
    · exact hn
    · exact (h M' hb).2 N hrest

theorem n0LeastGirsn {R : DbUlc → Prop} (hR : CandidateGirsn R) (M : DbUlc) (hM : N0Girsn M) :
    R M := by
  have hacc := acc_of_snUlc hM.1
  induction hacc with
  | intro M _ ih =>
    exact hR.cr3 M (hM.2 M .refl) fun M' hb => ih M' hb (n0CandidateGirsn.cr2 M M' hM hb)

/-- **Proposition (intersections of candidates).** Let `N₀` be the set of the terms `M ∈ SN` such
that no reduction of `M` ends in an abstraction. Then `N₀` is a candidate, and it is contained in
every candidate. So `N₀` is the intersection of all candidates.

In Lean: `N₀` is `N0Girsn`, and the intersection of all candidates is the predicate
`fun M => ∀ R, CandidateGirsn R → R M`. -/
@[book "prop:girsn-forall"]
theorem n0Girsn :
    CandidateGirsn N0Girsn ∧ (∀ R, CandidateGirsn R → ∀ M, N0Girsn M → R M) ∧
      N0Girsn = fun M => ∀ R, CandidateGirsn R → R M :=
  ⟨n0CandidateGirsn, fun _ hR => n0LeastGirsn hR,
    funext fun M => propext ⟨fun h _ hR => n0LeastGirsn hR M h, fun h => h _ n0CandidateGirsn⟩⟩

/-! ### Interpretation of types -/

/-- **Definition (interpretation of types).** `ρ[X ↦ R]` is `ρ` with `X` sent to `R`.

In Lean: the type variable `X` bound by the innermost `∀` is the index `0`, so `ρ[X ↦ R]` puts
`R` at `0` and moves `ρ` up by one. -/
@[book "def:girsn-interpretation"]
def consValGirsn (R : DbUlc → Prop) (ρ : ℕ → DbUlc → Prop) : ℕ → DbUlc → Prop
  | 0 => R
  | i + 1 => ρ i

/-- **Definition (interpretation of types).** A valuation `ρ` assigns a candidate `ρ X` to each
type variable `X`. The interpretation `⟦A⟧ρ` of a type `A` is defined by recursion on `A`:
`⟦X⟧ρ = ρ X`, `⟦A → B⟧ρ = ⟦A⟧ρ → ⟦B⟧ρ` and `⟦∀X.A⟧ρ = ⋂_{R ∈ 𝒞} ⟦A⟧ρ[X ↦ R]`.

In Lean: a valuation is any `ρ : ℕ → DbUlc → Prop` on the type indices, and the statements below
ask that each `ρ i` be a candidate. The intersection over all candidates is a quantifier over all
predicates `R` with `CandidateGirsn R`, which is again a `Prop`. -/
@[book "def:girsn-interpretation"]
def InterpGirsn : TySysf → (ℕ → DbUlc → Prop) → DbUlc → Prop
  | .tvar i, ρ => ρ i
  | .arr A B, ρ => ArrowGirsn (InterpGirsn A ρ) (InterpGirsn B ρ)
  | .all A, ρ => fun M => ∀ R, CandidateGirsn R → InterpGirsn A (consValGirsn R ρ) M

theorem consValGirsn_candidate {R : DbUlc → Prop} {ρ : ℕ → DbUlc → Prop}
    (hR : CandidateGirsn R) (hρ : ∀ i, CandidateGirsn (ρ i)) :
    ∀ i, CandidateGirsn (consValGirsn R ρ i)
  | 0 => hR
  | i + 1 => hρ i

/-- **Theorem (types are candidates).** For every type `A` and every valuation `ρ`, the set
`⟦A⟧ρ` is a candidate.

In Lean: for every `ρ` such that each `ρ i` is a candidate. -/
@[book "thm:girsn-candidates"]
theorem candidatesGirsn : ∀ (A : TySysf) (ρ : ℕ → DbUlc → Prop),
    (∀ i, CandidateGirsn (ρ i)) → CandidateGirsn (InterpGirsn A ρ)
  | .tvar i, _, hρ => hρ i
  | .arr A B, ρ, hρ => arrowGirsn (candidatesGirsn A ρ hρ) (candidatesGirsn B ρ hρ)
  | .all A, ρ, hρ => by
    have h : ∀ R, CandidateGirsn R → CandidateGirsn (InterpGirsn A (consValGirsn R ρ)) :=
      fun R hR => candidatesGirsn A _ (consValGirsn_candidate hR hρ)
    exact {
      cr1 := fun M hM => (h _ snCandidateGirsn).cr1 M (hM _ snCandidateGirsn)
      cr2 := fun M M' hM hb R hR => (h R hR).cr2 M M' (hM R hR) hb
      cr3 := fun M hn hred R hR => (h R hR).cr3 M hn fun M' hb => hred M' hb R hR }

theorem interpGirsn_renTySysf (A : TySysf) (ξ : ℕ → ℕ) (ρ : ℕ → DbUlc → Prop) :
    InterpGirsn (renTySysf ξ A) ρ = InterpGirsn A (ρ ∘ ξ) := by
  induction A generalizing ξ ρ with
  | tvar _ => rfl
  | arr A B ihA ihB => simp only [renTySysf, InterpGirsn, ihA, ihB]
  | all A ih =>
    have e : ∀ R, consValGirsn R ρ ∘ upRenUlc ξ = consValGirsn R (ρ ∘ ξ) := by
      intro R
      funext i
      cases i <;> rfl
    simp only [renTySysf, InterpGirsn, ih, e]

theorem interpGirsn_sbTySysf (A : TySysf) (σ : ℕ → TySysf) (ρ : ℕ → DbUlc → Prop) :
    InterpGirsn (sbTySysf σ A) ρ = InterpGirsn A (fun i => InterpGirsn (σ i) ρ) := by
  induction A generalizing σ ρ with
  | tvar _ => rfl
  | arr A B ihA ihB => simp only [sbTySysf, InterpGirsn, ihA, ihB]
  | all A ih =>
    have e : ∀ R, (fun i => InterpGirsn (upTySysf σ i) (consValGirsn R ρ)) =
        consValGirsn R fun i => InterpGirsn (σ i) ρ := by
      intro R
      funext i
      cases i with
      | zero => rfl
      | succ i => exact interpGirsn_renTySysf (σ i) Nat.succ (consValGirsn R ρ)
    simp only [sbTySysf, InterpGirsn, ih, e]

theorem interpGirsn_instTySysf (A B : TySysf) (ρ : ℕ → DbUlc → Prop) :
    InterpGirsn (instTySysf A B) ρ = InterpGirsn A (consValGirsn (InterpGirsn B ρ) ρ) := by
  rw [instTySysf, interpGirsn_sbTySysf]
  congr 1
  funext i
  cases i <;> rfl

theorem interpGirsn_congr (A : TySysf) (ρ ρ' : ℕ → DbUlc → Prop)
    (h : ∀ i, FreeTySysf i A → ρ i = ρ' i) : InterpGirsn A ρ = InterpGirsn A ρ' := by
  induction A generalizing ρ ρ' with
  | tvar i => exact h i rfl
  | arr A B ihA ihB =>
    simp only [InterpGirsn]
    rw [ihA ρ ρ' fun i hi => h i (Or.inl hi), ihB ρ ρ' fun i hi => h i (Or.inr hi)]
  | all A ih =>
    have e : ∀ R, InterpGirsn A (consValGirsn R ρ) = InterpGirsn A (consValGirsn R ρ') := by
      intro R
      refine ih _ _ fun i hi => ?_
      cases i with
      | zero => rfl
      | succ i => exact h i hi
    simp only [InterpGirsn, e]

/-- **Proposition (substitution in types).** (1) If `ρ X = σ X` for each `X ∈ FTV(A)`, then
`⟦A⟧ρ = ⟦A⟧σ`. (2) For all types `A` and `B`, `⟦A[X := B]⟧ρ = ⟦A⟧ρ[X ↦ ⟦B⟧ρ]`.

In Lean: the valuations are `ρ` and `ρ'`, and in part 2 `X` is the index `0` of `A`, so
`A[X := B]` is `instTySysf A B`. -/
@[book "prop:girsn-substitution"]
theorem substitutionGirsn :
    (∀ (A : TySysf) (ρ ρ' : ℕ → DbUlc → Prop), (∀ i, FreeTySysf i A → ρ i = ρ' i) →
      InterpGirsn A ρ = InterpGirsn A ρ') ∧
    ∀ (A B : TySysf) (ρ : ℕ → DbUlc → Prop),
      InterpGirsn (instTySysf A B) ρ = InterpGirsn A (consValGirsn (InterpGirsn B ρ) ρ) :=
  ⟨interpGirsn_congr, interpGirsn_instTySysf⟩

/-! ### Girard's theorem -/

theorem lamAuxGirsn {R S : DbUlc → Prop} (hR : CandidateGirsn R) (hS : CandidateGirsn S)
    (P : DbUlc) (hP : Acc (flip BetaUlc) P) :
    ∀ N, Acc (flip BetaUlc) N → R N → (∀ N, R N → S (betaContrUlc P N)) →
      S (.app (.lam P) N) := by
  induction hP with
  | intro P _ ihP =>
    intro N hN
    induction hN with
    | intro N hNa ihN =>
      intro hRN h
      refine hS.cr3 _ (fun _ e => nomatch e) fun Q hb => ?_
      rcases betaUlc_app_inv hb with ⟨P', hP', rfl⟩ | ⟨M', hM', rfl⟩ | ⟨N', hN', rfl⟩
      · cases hP'
        exact h N hRN
      · obtain ⟨P', rfl, hPP'⟩ := betaUlc_lam_inv hM'
        exact ihP P' hPP' N (Acc.intro N hNa) hRN fun N hN =>
          hS.cr2 _ _ (h N hN) ((substStepStlc hPP').2 N)
      · exact ihN N' hN' (hR.cr2 N N' hRN hN') h

/-- **Lemma (abstractions in an arrow).** Let `R` and `S` be candidates. If `P[x := N] ∈ S` for
every `N ∈ R`, then `λx.P ∈ R → S`.

In Lean: `x` is the index `0` of `P`, and `P[x := N]` is the contractum `betaContrUlc P N`. -/
@[book "lem:girsn-abstraction"]
theorem abstractionGirsn {R S : DbUlc → Prop} {P : DbUlc} (hR : CandidateGirsn R)
    (hS : CandidateGirsn S) (h : ∀ N, R N → S (betaContrUlc P N)) :
    ArrowGirsn R S (.lam P) := by
  have hP : Acc (flip BetaUlc) P :=
    acc_of_acc_sbUlc _ (acc_of_snUlc (hS.cr1 _ (h _ (idxCandidateGirsn hR 0)))) P
      (betaContrUlc_eq P _).symm
  exact fun N hN => lamAuxGirsn hR hS P hP N (acc_of_snUlc (hR.cr1 N hN)) hN h

/-- **Theorem (adequacy).** Let `x₁ : A₁, …, xₙ : Aₙ ⊢ M : B` in System F in the style of Curry.
Let `ρ` be a valuation, and let `N_i ∈ ⟦A_i⟧ρ` for `i = 1, …, n`. Then
`M[x₁ := N₁, …, xₙ := Nₙ] ∈ ⟦B⟧ρ`.

In Lean: the simultaneous substitution is `sbUlc σ M`, where `σ i` is in the interpretation of
the type of the index `i` in the context, and each `ρ i` is a candidate. -/
@[book "thm:girsn-adequacy"]
theorem adequacyGirsn {Γ : CtxSysf} {M : DbUlc} {B : TySysf} (h : HasTypeCuSysf Γ M B)
    (ρ : ℕ → DbUlc → Prop) (σ : ℕ → DbUlc) (hρ : ∀ i, CandidateGirsn (ρ i))
    (hσ : ∀ (i : ℕ) (A : TySysf), Γ[i]? = some A → InterpGirsn A ρ (σ i)) :
    InterpGirsn B ρ (sbUlc σ M) := by
  induction h generalizing ρ σ with
  | var h => exact hσ _ _ h
  | @lam Γ A B M _ ih =>
    refine abstractionGirsn (candidatesGirsn A ρ hρ) (candidatesGirsn B ρ hρ) fun N hN => ?_
    have e : sbUlc (consUlc N DbUlc.idx) ∘ upUlc σ = consUlc N σ := by
      funext i
      cases i with
      | zero => rfl
      | succ i => exact (sbUlc_cons_renUlc _ _ _).trans (sbUlc_idx _)
    rw [betaContrUlc_eq, sbUlc_sbUlc, e]
    refine ih ρ (consUlc N σ) hρ fun i C hi => ?_
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact hN
    | succ i => exact hσ i C (by simpa using hi)
  | app _ _ ihM ihN => exact ihM ρ σ hρ hσ _ (ihN ρ σ hρ hσ)
  | @gen Γ A M _ ih =>
    intro R hR
    refine ih (consValGirsn R ρ) σ (consValGirsn_candidate hR hρ) fun i C hi => ?_
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨C', hc, rfl⟩ := hi
    rw [shiftTySysf, interpGirsn_renTySysf]
    exact hσ i C' hc
  | @inst Γ M A B _ ih =>
    rw [interpGirsn_instTySysf]
    exact ih ρ σ hρ hσ _ (candidatesGirsn B ρ hρ)

/-- **Theorem (Girard's normalization theorem).** Every term that is typable in System F, in the
style of Church or of Curry, is strongly normalizing.

In Lean: a term in the style of Curry is a pure term typable by `HasTypeCuSysf`, and a term in
the style of Church is strongly normalizing for the reduction `BetaSysf`, with its `β∀`-steps. -/
@[book "thm:girsn-girard"]
theorem girardGirsn :
    (∀ (Γ : CtxSysf) (M : DbUlc) (A : TySysf), HasTypeCuSysf Γ M A → SNUlc M) ∧
    ∀ (Γ : CtxSysf) (M : TmSysf) (A : TySysf), HasTypeSysf Γ M A → SNSysf M := by
  have curry : ∀ (Γ : CtxSysf) (M : DbUlc) (A : TySysf), HasTypeCuSysf Γ M A → SNUlc M := by
    intro Γ M A h
    have hρ : ∀ _ : ℕ, CandidateGirsn SNUlc := fun _ => snCandidateGirsn
    have hR := adequacyGirsn h (fun _ => SNUlc) DbUlc.idx hρ fun i B _ =>
      idxCandidateGirsn (candidatesGirsn B _ hρ) i
    rw [sbUlc_idx] at hR
    exact (candidatesGirsn A _ hρ).cr1 M hR
  exact ⟨curry, fun Γ M A h => erasureGirsn (curry Γ _ A (hasTypeCuSysf_eraseSysf h))⟩

/-! ### Consistency -/

theorem closedInUlc_renUlc_girsn {M : DbUlc} {j k : ℕ} {ρ : ℕ → ℕ} (h : ClosedInUlc j M)
    (hρ : ∀ i, i < j → ρ i < k) : ClosedInUlc k (renUlc ρ M) := by
  induction M generalizing j k ρ with
  | idx i => exact hρ i h
  | fv _ => exact False.elim h
  | lam M ih =>
    simp only [ClosedInUlc, renUlc] at h ⊢
    refine ih h fun i hi => ?_
    cases i with
    | zero => exact Nat.succ_pos k
    | succ i => exact Nat.succ_lt_succ (hρ i (by omega))
  | app M N ihM ihN =>
    simp only [ClosedInUlc, renUlc] at h ⊢
    exact ⟨ihM h.1 hρ, ihN h.2 hρ⟩

theorem closedInUlc_sbUlc_girsn {M : DbUlc} {j k : ℕ} {σ : ℕ → DbUlc} (h : ClosedInUlc j M)
    (hσ : ∀ i, i < j → ClosedInUlc k (σ i)) : ClosedInUlc k (sbUlc σ M) := by
  induction M generalizing j k σ with
  | idx i => exact hσ i h
  | fv _ => exact False.elim h
  | lam M ih =>
    simp only [ClosedInUlc, sbUlc] at h ⊢
    refine ih h fun i hi => ?_
    cases i with
    | zero => exact Nat.succ_pos k
    | succ i =>
      exact closedInUlc_renUlc_girsn (ρ := Nat.succ) (M := σ i) (hσ i (by omega))
        fun _ hi' => Nat.succ_lt_succ hi'
  | app M N ihM ihN =>
    simp only [ClosedInUlc, sbUlc] at h ⊢
    exact ⟨ihM h.1 hσ, ihN h.2 hσ⟩

theorem closedInUlc_of_betaUlc_girsn {M N : DbUlc} (h : BetaUlc M N) {k : ℕ}
    (hM : ClosedInUlc k M) : ClosedInUlc k N := by
  induction h generalizing k with
  | beta M N =>
    simp only [ClosedInUlc] at hM
    rw [betaContrUlc_eq]
    refine closedInUlc_sbUlc_girsn hM.1 fun i hi => ?_
    cases i with
    | zero => exact hM.2
    | succ i => exact Nat.lt_of_succ_lt_succ hi
  | appL N _ ih =>
    simp only [ClosedInUlc] at hM ⊢
    exact ⟨ih hM.1, hM.2⟩
  | appR M _ ih =>
    simp only [ClosedInUlc] at hM ⊢
    exact ⟨hM.1, ih hM.2⟩
  | lam _ ih =>
    simp only [ClosedInUlc] at hM ⊢
    exact ih hM

theorem closedInUlc_of_rtg_girsn {M N : DbUlc} (h : ReflTransGen BetaUlc M N) {k : ℕ}
    (hM : ClosedInUlc k M) : ClosedInUlc k N := by
  induction h with
  | refl => exact hM
  | tail _ hb ih => exact closedInUlc_of_betaUlc_girsn hb ih

theorem closedInUlc_of_hasTypeCuSysf {Γ : CtxSysf} {M : DbUlc} {A : TySysf}
    (h : HasTypeCuSysf Γ M A) : ClosedInUlc Γ.length M := by
  induction h with
  | @var Γ i A h =>
    simp only [ClosedInUlc]
    by_contra hi
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  | lam _ ih => exact ih
  | app _ _ ihM ihN => exact ⟨ihM, ihN⟩
  | gen _ ih =>
    rw [List.length_map] at ih
    exact ih
  | inst _ _ ih => exact ih

theorem wnGirsn {M : DbUlc} (h : SNUlc M) : WNUlc M := by
  have hacc := acc_of_snUlc h
  clear h
  induction hacc with
  | intro M _ ih =>
    by_cases hn : NormalUlc M
    · exact ⟨M, .refl, hn⟩
    · simp only [NormalUlc, not_forall, not_not] at hn
      obtain ⟨N, hN⟩ := hn
      obtain ⟨P, hP, hPn⟩ := ih N hN
      exact ⟨P, .head hN hP, hPn⟩

/-- **Proposition (closed normal terms).** Every closed pure term in normal form is an
abstraction. -/
@[book "prop:girsn-no-closed-normal"]
theorem noClosedNormalGirsn (M : DbUlc) (hc : ClosedInUlc 0 M) (hn : NormalUlc M) :
    ∃ P, M = .lam P := by
  induction M with
  | idx i => exact absurd hc (Nat.not_lt_zero i)
  | fv _ => exact False.elim hc
  | lam P _ => exact ⟨P, rfl⟩
  | app M N ihM _ =>
    have hc' : ClosedInUlc 0 M ∧ ClosedInUlc 0 N := hc
    obtain ⟨P, rfl⟩ := ihM hc'.1 fun M' hb => hn _ (.appL N hb)
    exact absurd (BetaUlc.beta P N) (hn _)

/-- **Theorem (consistency).** No closed term of System F, in the style of Church or of Curry,
has the type `∀X.X`.

In Lean: a closed term is a term typable in the empty context. The consequence for second-order
propositional logic, that it does not derive `⊥`, is not stated. -/
@[book "thm:girsn-consistency"]
theorem consistencyGirsn :
    (∀ M : DbUlc, ¬ HasTypeCuSysf [] M (.all (.tvar 0))) ∧
    ∀ M : TmSysf, ¬ HasTypeSysf [] M (.all (.tvar 0)) := by
  have curry : ∀ M : DbUlc, ¬ HasTypeCuSysf [] M (.all (.tvar 0)) := by
    intro M h
    have hρ : ∀ _ : ℕ, CandidateGirsn SNUlc := fun _ => snCandidateGirsn
    have hM := adequacyGirsn h (fun _ => SNUlc) DbUlc.idx hρ fun i B hi => by simp at hi
    rw [sbUlc_idx] at hM
    have h0 : N0Girsn M := hM N0Girsn n0CandidateGirsn
    obtain ⟨N, hMN, hN⟩ := wnGirsn h0.1
    have hc : ClosedInUlc 0 N := closedInUlc_of_rtg_girsn hMN (closedInUlc_of_hasTypeCuSysf h)
    obtain ⟨P, rfl⟩ := noClosedNormalGirsn N hc hN
    exact h0.2 _ hMN P rfl
  exact ⟨curry, fun M h => curry _ (hasTypeCuSysf_eraseSysf h)⟩

/-! ### Candidates in Lean

The code of the section on candidates in Lean, for any type `T` of terms with a one-step
reduction `Step` and a predicate `Neutral`. -/

namespace Girsn

universe u

variable {T : Type u} (Step : T → T → Prop) (Neutral : T → Prop)

/-- SN as an inductive predicate: a term is in SN when all its one-step reducts are. -/
inductive SN : T → Prop where
  | intro {m : T} : (∀ n, Step m n → SN n) → SN m

/-- A candidate, with one field for each condition. -/
structure Candidate (R : T → Prop) : Prop where
  cr1 : ∀ m, R m → SN Step m
  cr2 : ∀ m n, R m → Step m n → R n
  cr3 : ∀ m, Neutral m → (∀ n, Step m n → R n) → R m

theorem sn_candidate : Candidate Step Neutral (SN Step) where
  cr1 := fun _ h => h
  cr2 := fun _ _ h hs => match h with | .intro k => k _ hs
  cr3 := fun _ _ k => .intro k

/-- The intersection over all candidates, with `F R` the interpretation of a type when its
variable is read as `R`. -/
def Inter (F : (T → Prop) → T → Prop) : T → Prop :=
  fun m => ∀ R, Candidate Step Neutral R → F R m

theorem inter_candidate (F : (T → Prop) → T → Prop)
    (hF : ∀ R, Candidate Step Neutral R → Candidate Step Neutral (F R)) :
    Candidate Step Neutral (Inter Step Neutral F) where
  cr1 := fun m h => (hF _ (sn_candidate Step Neutral)).cr1 m (h _ (sn_candidate Step Neutral))
  cr2 := fun m n h hs R hR => (hF R hR).cr2 m n (h R hR) hs
  cr3 := fun m hn k R hR => (hF R hR).cr3 m hn (fun n hs => k n hs R hR)

end Girsn

end Math3.F7
