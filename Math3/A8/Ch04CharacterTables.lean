/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.GroupTheory.QuotientGroup.Defs
import Math3.A8.Ch03CharactersOrthogonality
import Math3.Core

/-!
# A8 Representations of Finite Groups, Chapter 4: Character tables

This file states the chapter on character tables. It covers:

* the character table of a group;
* the kernel of a character and the kernel of its representation;
* the lift of a character from a quotient;
* class algebra constants and the count of commuting pairs.

Not stated here: column orthogonality, the bijection of lifted characters, normal subgroups,
simplicity, the center and the derived subgroup read from the table, direct products, the
tables of `D4`, `Q8` and `A5`, and the class constants from the table. The handbook gives the
reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open Representation Module

namespace Math3.A8

/-- **Character table.** The character table of $G$ is the $r \times r$ matrix $X$ with the
entries $X_{ij} = \chi_i(g_j)$. Its rows are the irreducible characters and its columns are the
classes. We take $\chi_1 = 1$ and $C_1 = \{1\}$, so the first row is all $1$ and the first
column holds the degrees. The class sizes are written above or under the columns.

In Lean: the table as a function of an irreducible character `χ ∈ irrBook G` and a class `C`,
with the value of `χ` at a chosen element of `C`. The order of the rows and columns is not part
of the data. -/
@[book "def:ctab-table"]
noncomputable def characterTableBook (G : Type*) [Group G] : irrBook G → ConjClasses G → ℂ :=
  fun χ C => χ.1 (Classical.choose C.exists_rep)

/-- **Kernel of a character.** The kernel of a character $\chi$ of $G$ is
$\ker\chi = \{g \in G : \chi(g) = \chi(1)\}$. A character is faithful if its kernel is $\{1\}$.

In Lean: the set of the `g` with `χ g = χ 1`, for every function `χ : G → ℂ`.
`IsFaithfulBook` is the second sentence. -/
@[book "def:ctab-kernel"]
def characterKernelBook {G : Type*} [Group G] (χ : G → ℂ) : Set G :=
  {g | χ g = χ 1}

/-- A function on `G` is faithful when its kernel is `{1}`. -/
def IsFaithfulBook {G : Type*} [Group G] (χ : G → ℂ) : Prop :=
  characterKernelBook χ = {1}

/-- If the character of a finite group over `ℂ` takes the value `dim V` at `g`, then `ρ g` is
the identity. -/
theorem ctab_eq_one_of_char {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (g : G)
    (hg : ρ.character g = finrank ℂ V) : ρ g = 1 := by
  obtain ⟨hsup, hroot⟩ := msk_diagonalizable ρ g (orderOf_pos g) rfl
  obtain ⟨s, hs, htr⟩ := chor_trace_eigen (ρ g) hsup
  have h1 : ρ.character g =
      ∑ μ ∈ s, μ * (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ) :=
    htr (ρ g) id (fun μ v hv => Module.End.mem_eigenspace_iff.mp hv)
  have hn : (finrank ℂ V : ℂ) =
      ∑ μ ∈ s, 1 * (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ) := by
    have h := htr LinearMap.id (fun _ => 1) (fun μ v _ => (one_smul ℂ v).symm)
    rwa [LinearMap.trace_id] at h
  have hnorm : ∀ μ ∈ s, ‖μ‖ = 1 := fun μ hμ =>
    Complex.norm_eq_one_of_pow_eq_one (hroot μ ((hs μ).mp hμ)) (orderOf_pos g).ne'
  have hsum : ∑ μ ∈ s, (1 - μ.re) * (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℝ) = 0 := by
    have h2 : ∑ μ ∈ s, (1 - μ) * (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℂ) = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [← hn, ← h1, hg, sub_self]
    have h3 := congrArg Complex.re h2
    simpa [Complex.re_sum] using h3
  have hle : ∀ μ ∈ s, 0 ≤ (1 - μ.re) * (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℝ) :=
    fun μ hμ => mul_nonneg (sub_nonneg.mpr ((Complex.re_le_norm μ).trans (hnorm μ hμ).le))
      (Nat.cast_nonneg _)
  have hone : ∀ μ ∈ s, μ = 1 := by
    intro μ hμ
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hle).mp hsum μ hμ
    have hne : Module.End.eigenspace (ρ g) μ ≠ ⊥ :=
      Module.End.hasEigenvalue_iff.mp ((hs μ).mp hμ)
    have hpos : (finrank ℂ (Module.End.eigenspace (ρ g) μ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (fun h => hne (Submodule.finrank_eq_zero.mp h))
    have hre : μ.re = 1 := by
      have := (mul_eq_zero.mp h0).resolve_right hpos
      linarith
    have him : μ.im = 0 := by
      refine Complex.abs_re_eq_norm.mp ?_
      rw [hre, hnorm μ hμ, abs_one]
    exact Complex.ext (by simp [hre]) (by simp [him])
  have hbot : ∀ μ : ℂ, μ ≠ 1 → Module.End.eigenspace (ρ g) μ = ⊥ := by
    intro μ hμ
    by_contra h
    exact hμ (hone μ ((hs μ).mpr (Module.End.hasEigenvalue_iff.mpr h)))
  have htop : Module.End.eigenspace (ρ g) 1 = ⊤ := by
    refine eq_top_iff.mpr (hsup.symm.le.trans (iSup_le fun μ => ?_))
    by_cases hμ : μ = 1
    · rw [hμ]
    · rw [hbot μ hμ]
      exact bot_le
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ Module.End.eigenspace (ρ g) 1 := by
    rw [htop]
    exact Submodule.mem_top
  exact (Module.End.mem_eigenspace_iff.mp hv).trans (one_smul ℂ v)

/-- **The kernel is read from the row.** Let $\chi$ be the character of a representation $\rho$.
1. $\ker\chi = \ker\rho$. In particular $\ker\chi$ is a normal subgroup, and it is a union of
classes.
2. If $\chi = \sum_i a_i\chi_i$ with irreducible characters $\chi_i$ and integers $a_i > 0$,
then $\ker\chi = \bigcap_i \ker\chi_i$.

In Lean: part 1 for a finite group and `V` of finite dimension over `ℂ`. The kernel of `ρ` is
`MonoidHom.ker ρ`, a normal subgroup, and the kernel of `χ` is closed under conjugation.

Partial: Part 2, the kernel of a sum of irreducible characters, is not proved here. -/
@[book "prop:ctab-kernel"]
theorem ctab_kernel {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    characterKernelBook ρ.character = (MonoidHom.ker ρ : Set G) ∧ (MonoidHom.ker ρ).Normal ∧
      ∀ g h : G, g ∈ characterKernelBook ρ.character →
        h * g * h⁻¹ ∈ characterKernelBook ρ.character := by
  refine ⟨Set.ext fun g => ⟨fun hg => ?_, fun hg => ?_⟩, inferInstance, fun g h hg => ?_⟩
  · have hg' : ρ.character g = ρ.character 1 := hg
    rw [char_one] at hg'
    exact MonoidHom.mem_ker.mpr (ctab_eq_one_of_char ρ g hg')
  · have h1 : ρ g = 1 := MonoidHom.mem_ker.mp hg
    change LinearMap.trace ℂ V (ρ g) = LinearMap.trace ℂ V (ρ 1)
    rw [h1, map_one ρ]
  · have hg' : ρ.character g = ρ.character 1 := hg
    change ρ.character (h * g * h⁻¹) = ρ.character 1
    rw [char_conj]
    exact hg'

/-- **Lift of a character.** The lift of a character $\psi$ of $G/N$ to $G$ is the character
$\tilde{\chi} = \psi \circ \pi$, with $\tilde{\chi}(g) = \psi(gN)$.

In Lean: the composite of `ψ : G ⧸ N → ℂ` with the quotient map. -/
@[book "def:ctab-lift"]
def liftCharacterBook {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (ψ : G ⧸ N → ℂ) :
    G → ℂ :=
  fun g => ψ (QuotientGroup.mk g)

/-- **Class algebra constants.** The class algebra constant $a_{ijk}$ is the number of pairs
$(x, y) \in C_i \times C_j$ with $xy = g_k$.

In Lean: the number of pairs `(x, y)` with `x` in the class `Ci`, `y` in the class `Cj` and
`x * y = g`, for an element `g` of the third class. -/
@[book "def:ctab-class-constants"]
noncomputable def classConstantBook {G : Type*} [Group G] (Ci Cj : ConjClasses G) (g : G) : ℕ :=
  Nat.card {p : G × G // ConjClasses.mk p.1 = Ci ∧ ConjClasses.mk p.2 = Cj ∧ p.1 * p.2 = g}

/-- **Commuting pairs.** Let $G$ have $k$ classes. The number of pairs $(x, y) \in G \times G$
with $xy = yx$ is $k|G|$.

In Lean: Mathlib's `card_comm_eq_card_conjClasses_mul_card`. -/
@[book "prop:ctab-commuting-pairs"]
theorem ctab_commuting_pairs (G : Type*) [Group G] [Finite G] :
    Nat.card {p : G × G // Commute p.1 p.2} = Nat.card (ConjClasses G) * Nat.card G :=
  card_comm_eq_card_conjClasses_mul_card G

end Math3.A8
