/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Logic.Relation
import Math3.A8.Ch08SymmetricGroup
import Math3.Core

/-!
# A8 Representations of Finite Groups, Chapter 9: Young tableaux

This file states the chapter on Young tableaux and the Specht modules. It covers:

* Young tableaux, standard tableaux, row groups and column groups;
* polytabloids and the Specht modules;
* Kostka numbers, hook lengths and border strips.

Not stated here: the action on polytabloids, the submodule theorem, the irreducibility of the
Specht modules, rational representations, dominance for tabloids, the Garnir relations, the
standard basis, the degree of `χ^λ`, the branching rule, the sum of the squares, Young's rule, the
hook length formula, the Murnaghan-Nakayama rule and the characters at an `n`-cycle. The handbook
gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

namespace Math3.A8

/-- **Young tableau.** A Young tableau of shape $\lambda$ is a filling of the diagram of
$\lambda$ with the numbers $1, \dots, n$, one number in each box. We write $t(i, j)$ for the
number in the box $(i, j)$.

In Lean: a bijection from the boxes of `youngDiagramBook lam` to `Fin n`, where `x : Fin n` is
the number `x + 1`. -/
@[book "def:ytab-tableau"]
abbrev tableauBook {n : ℕ} (lam : n.Partition) : Type :=
  fillingBook lam

/-- **Standard Young tableau.** A Young tableau is a standard Young tableau if its numbers
increase from left to right along each row and from top to bottom along each column.

In Lean: for two boxes in one row, the box to the right holds the larger number, and for two
boxes in one column, the lower box holds the larger number. -/
@[book "def:ytab-standard"]
def IsStandardBook {n : ℕ} {lam : n.Partition} (t : tableauBook lam) : Prop :=
  (∀ b c : youngDiagramBook lam, b.1.1 = c.1.1 → b.1.2 < c.1.2 → t b < t c) ∧
    ∀ b c : youngDiagramBook lam, b.1.2 = c.1.2 → b.1.1 < c.1.1 → t b < t c

/-- The permutations that keep each fiber of `f`: `σ` maps each set $\{x \mid f(x) = r\}$ onto
itself exactly when `f (σ x) = f x` for all `x`. -/
def keepFibersBook {n : ℕ} (f : Fin n → ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {σ | ∀ x, f (σ x) = f x}
  one_mem' _ := rfl
  mul_mem' {σ τ} hσ hτ x := (hσ (τ x)).trans (hτ x)
  inv_mem' {σ} hσ x := by
    have h := hσ (σ⁻¹ x)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h
    exact h.symm

/-- **Row group and column group.** Let $t$ be a Young tableau. The row group $R_t$ is the group
of the permutations $\sigma \in S_n$ that map the set of numbers of each row of $t$ onto itself.
The column group $C_t$ is the group of the permutations that map the set of numbers of each
column of $t$ onto itself.

In Lean: `rowGroupBook t` is $R_t$, the permutations that keep the row of each number, and
`columnGroupBook t` is $C_t$. -/
@[book "def:ytab-row-column-groups"]
def rowGroupBook {n : ℕ} {lam : n.Partition} (t : tableauBook lam) :
    Subgroup (Equiv.Perm (Fin n)) :=
  keepFibersBook fun x => (t.symm x).1.1

/-- The column group $C_t$: the permutations that keep the column of each number. -/
def columnGroupBook {n : ℕ} {lam : n.Partition} (t : tableauBook lam) :
    Subgroup (Equiv.Perm (Fin n)) :=
  keepFibersBook fun x => (t.symm x).1.2

open scoped Classical in
/-- **Polytabloid.** Let $t$ be a Young tableau of shape $\lambda$. The polytabloid of $t$ is the
vector $e_t = \kappa_t\{t\} = \sum_{q \in C_t} \varepsilon(q)\, \{qt\}$ of $M^\lambda$.

In Lean: the sum over `q` in `columnGroupBook t` of the sign of `q` times the basis vector of the
tabloid of `t.trans q`, the tableau $qt$. -/
@[book "def:ytab-polytabloid"]
noncomputable def polytabloidBook {n : ℕ} {lam : n.Partition} (t : tableauBook lam) :
    MonoidAlgebra ℂ (tabloidBook lam) :=
  ∑ q : columnGroupBook t, ((Equiv.Perm.sign (q : Equiv.Perm (Fin n)) : ℤ) : ℂ) •
    MonoidAlgebra.single (Quotient.mk'' (t.trans (q : Equiv.Perm (Fin n))) : tabloidBook lam) 1

/-- **Specht module.** The Specht module $S^\lambda$ is the subspace of $M^\lambda$ spanned by the
polytabloids $e_t$ of all Young tableaux $t$ of shape $\lambda$.

In Lean: the span of the vectors `polytabloidBook t` in the space of `youngModuleBook lam`. -/
@[book "def:ytab-specht"]
noncomputable def spechtBook {n : ℕ} (lam : n.Partition) :
    Submodule ℂ (MonoidAlgebra ℂ (tabloidBook lam)) :=
  Submodule.span ℂ (Set.range (polytabloidBook (lam := lam)))

/-- **Kostka number.** Let $\lambda$ and $\mu$ be partitions of $n$. The Kostka number
$K_{\lambda\mu}$ is the number of fillings of $\lambda$ with content $\mu$ whose rows increase
weakly from left to right and whose columns increase strictly from top to bottom.

In Lean: the number of the maps `T` from the boxes of $\lambda$ to the numbers `1, 2, ...` that
take each value `i` on exactly $\mu_i$ boxes, weakly increase along the rows and strictly
increase down the columns. -/
@[book "def:ytab-kostka"]
noncomputable def kostkaBook {n : ℕ} (lam mu : n.Partition) : ℕ :=
  Nat.card {T : youngDiagramBook lam → ℕ //
    (∀ b, 1 ≤ T b) ∧ (∀ i, 1 ≤ i → Nat.card {b // T b = i} = partBook mu i) ∧
      (∀ b c : youngDiagramBook lam, b.1.1 = c.1.1 → b.1.2 < c.1.2 → T b ≤ T c) ∧
        ∀ b c : youngDiagramBook lam, b.1.2 = c.1.2 → b.1.1 < c.1.1 → T b < T c}

/-- The part $\lambda'_j$ of the conjugate partition: the number of the parts $\lambda_i \ge j$. -/
def conjPartBook {n : ℕ} (lam : n.Partition) (j : ℕ) : ℕ :=
  Multiset.card (lam.parts.filter fun a => j ≤ a)

/-- The hook of the box $(i, j)$: the boxes $(i, j')$ with $j' \ge j$ and $(i', j)$ with
$i' \ge i$. -/
def hookBook {n : ℕ} (lam : n.Partition) (i j : ℕ) : Set (ℕ × ℕ) :=
  {b | b ∈ youngDiagramBook lam ∧ ((b.1 = i ∧ j ≤ b.2) ∨ (b.2 = j ∧ i ≤ b.1))}

/-- **Hook length.** Let $\lambda$ be a partition and $(i, j)$ a box of $\lambda$. The hook of
$(i, j)$ is the set of the boxes $(i, j')$ with $j' \ge j$ and $(i', j)$ with $i' \ge i$. The
hook length $h(i, j)$ is the number of boxes in the hook:
$h(i, j) = (\lambda_i - j) + (\lambda'_j - i) + 1$.

In Lean: the formula, with $\lambda'_j$ as `conjPartBook lam j`. The hook itself is
`hookBook lam i j`. -/
@[book "def:ytab-hook"]
def hookLengthBook {n : ℕ} (lam : n.Partition) (i j : ℕ) : ℕ :=
  (partBook lam i - j) + (conjPartBook lam j - i) + 1

/-- Two boxes are adjacent when they share an edge. -/
def AdjacentBoxBook (b c : ℕ × ℕ) : Prop :=
  (b.1 = c.1 ∧ (b.2 + 1 = c.2 ∨ c.2 + 1 = b.2)) ∨ (b.2 = c.2 ∧ (b.1 + 1 = c.1 ∨ c.1 + 1 = b.1))

/-- **Border strip.** A skew diagram $\gamma = \lambda/\nu$ is a border strip of $\lambda$ if it
has these properties. It is not empty, any two of its boxes are joined by a chain of adjacent
boxes of $\gamma$, and it contains no $2 \times 2$ square of boxes. Its size $|\gamma|$ is the
number of its boxes, and its height $\operatorname{ht}(\gamma)$ is the number of its rows minus
$1$.

In Lean: `γ` is the set of the boxes of $\lambda$ that are not boxes of $\nu$, where the diagram
of $\nu$ lies in that of $\lambda$. The size is `borderSizeBook γ` and the height is
`borderHeightBook γ`. -/
@[book "def:ytab-border-strip"]
def IsBorderStripBook {n m : ℕ} (lam : n.Partition) (nu : m.Partition) (γ : Set (ℕ × ℕ)) :
    Prop :=
  youngDiagramBook nu ⊆ youngDiagramBook lam ∧ γ = youngDiagramBook lam \ youngDiagramBook nu ∧
    γ.Nonempty ∧
      (∀ b ∈ γ, ∀ c ∈ γ, Relation.ReflTransGen (fun x y => x ∈ γ ∧ y ∈ γ ∧ AdjacentBoxBook x y)
        b c) ∧
        ¬∃ i j, (i, j) ∈ γ ∧ (i + 1, j) ∈ γ ∧ (i, j + 1) ∈ γ ∧ (i + 1, j + 1) ∈ γ

/-- The size of a border strip: the number of its boxes. -/
noncomputable def borderSizeBook (γ : Set (ℕ × ℕ)) : ℕ :=
  Nat.card γ

/-- The height of a border strip: the number of its rows minus `1`. -/
noncomputable def borderHeightBook (γ : Set (ℕ × ℕ)) : ℕ :=
  Nat.card (Prod.fst '' γ) - 1

end Math3.A8
