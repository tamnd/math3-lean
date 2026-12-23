/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RingTheory.Valuation.RamificationGroup
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Math3.Core

/-!
# T5 Local Fields, Chapter 7: Ramification groups

This file states the chapter on ramification groups. It covers:

* the ramification groups in the lower numbering;
* the first group is everything, and the groups decrease;
* the wild inertia group and the breaks;
* the Herbrand function;
* the upper numbering.

Not stated here: the generator of the ring of integers, the bound by one element, the other
first properties, the quotients of the chain and the orders, the solvability of the Galois
groups, the function of a quotient, the Herbrand function as a sum, Herbrand's theorem, the
towers, the upper numbering of a quotient, the infinite extensions, the theorem of Hasse and
Arf, the cyclotomic fields, the norm index in prime degree, the trace and the norm on the
levels, and the ramification polygon. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

open IsLocalRing

namespace Math3.T5

/-- **Ramification groups.** For $\sigma \in G$ let
$i_G(\sigma) = \min_{y \in \mathcal{O}_L} v_L(\sigma(y) - y)$, with $i_G(1) = \infty$. For a
real number $u \geq -1$ the **ramification group** with the number $u$ is
$G_u = \{\sigma \in G : i_G(\sigma) \geq u + 1\}$.

In Lean: for a group `G` that acts on a local ring `B` in the place of $\mathcal{O}_L$. For a
discrete valuation ring, $i_G(\sigma) \geq u + 1$ says that $\sigma(y) - y$ lies in the power
$\mathfrak{m}^{\lceil u \rceil + 1}$ of the maximal ideal for each `y`, so this is the
definition. -/
@[book "def:lrmg-group"]
def ramificationGroupBook (G B : Type*) [Group G] [CommRing B] [IsLocalRing B]
    [MulSemiringAction G B] (u : ℝ) : Set G :=
  {σ | ∀ y : B, σ • y - y ∈ maximalIdeal B ^ (⌈u⌉ + 1).toNat}

/-- **First properties.** (1) If $\mathcal{O}_L = \mathcal{O}_K[x]$, then
$i_G(\sigma) = v_L(\sigma(x) - x)$ for each $\sigma \in G$. (2) For $\sigma, \tau \in G$ we
have $i_G(\sigma\tau) \geq \min(i_G(\sigma), i_G(\tau))$ and
$i_G(\tau\sigma\tau^{-1}) = i_G(\sigma)$. (3) The $G_i$ are normal subgroups of $G$ with
$G = G_{-1} \supseteq G_0 \supseteq G_1 \supseteq \cdots$, and $G_i = 1$ for all large $i$.
(4) The group $G_0$ is the kernel of the action of $G$ on $\ell$. The extension $\ell/k$ is
Galois with $G/G_0 \cong \operatorname{Gal}(\ell/k)$, and $G_0 = \operatorname{Gal}(L/L_0)$
with the largest unramified extension $L_0$ of $K$ in $L$. So $\lvert G_0 \rvert = e$. (5) Let
$H$ be a subgroup of $G$ with the fixed field $M$. Then $H = \operatorname{Gal}(L/M)$ has the
ramification groups $H_i = H \cap G_i$. (6) Let $\sigma \in G_0$ and $i \geq 0$. Then
$\sigma \in G_i$ if and only if $\frac{\sigma(\Pi)}\Pi \in U_L^{(i)}$.

In Lean: the chain of part 3, $G_{-1} = G$ and $G_w \subseteq G_u$ for $u \leq w$. Partial:
the other parts, the normality and the end of the chain are left out. -/
@[book "prop:lrmg-lower"]
theorem lrmg_lower (G B : Type*) [Group G] [CommRing B] [IsLocalRing B]
    [MulSemiringAction G B] :
    ramificationGroupBook G B (-1) = Set.univ ∧
      ∀ u w : ℝ, u ≤ w → ramificationGroupBook G B w ⊆ ramificationGroupBook G B u := by
  refine ⟨Set.eq_univ_of_forall fun σ => ?_, fun u w huw σ hσ y => ?_⟩
  · have h : ⌈(-1 : ℝ)⌉ = -1 := by rw [Int.ceil_eq_iff]; norm_num
    change ∀ y : B, σ • y - y ∈ maximalIdeal B ^ (⌈(-1 : ℝ)⌉ + 1).toNat
    rw [h]
    intro y
    simp
  · have hn : (⌈u⌉ + 1).toNat ≤ (⌈w⌉ + 1).toNat :=
      Int.toNat_le_toNat (by linarith [Int.ceil_mono huw])
    exact Ideal.pow_le_pow_right hn (hσ y)

/-- The wild inertia group $G_1$. -/
def wildInertiaBook (G B : Type*) [Group G] [CommRing B] [IsLocalRing B]
    [MulSemiringAction G B] : Set G :=
  ramificationGroupBook G B 1

/-- **Wild inertia group and breaks.** The group $G_1$ is the **wild inertia group** of $L/K$.
A real number $t \geq -1$ is a **ramification break** of $L/K$ in the lower numbering if
$G_t \neq G_{t + \varepsilon}$ for all $\varepsilon > 0$.

In Lean: the breaks, with the groups of `ramificationGroupBook`. The wild inertia group is
`wildInertiaBook`. -/
@[book "def:lrmg-wild"]
def IsLowerBreakBook (G B : Type*) [Group G] [CommRing B] [IsLocalRing B]
    [MulSemiringAction G B] (t : ℝ) : Prop :=
  -1 ≤ t ∧ ∀ ε : ℝ, 0 < ε → ramificationGroupBook G B t ≠ ramificationGroupBook G B (t + ε)

/-- **Herbrand function.** The **Herbrand function** of $L/K$ is
$\varphi_{L/K}(u) = \int_0^u \frac{dt}{[G_0 : G_t]}$ for $u \geq 0$, and
$\varphi_{L/K}(u) = u$ for $-1 \leq u \leq 0$.

In Lean: for a finite group `G`, with $\frac 1{[G_0 : G_t]} = \frac{\lvert G_t \rvert}
{\lvert G_0 \rvert}$. -/
@[book "def:lrmg-herbrand"]
noncomputable def herbrandBook (G B : Type*) [Group G] [CommRing B] [IsLocalRing B]
    [MulSemiringAction G B] (u : ℝ) : ℝ :=
  if u ≤ 0 then u else
    ∫ t in (0 : ℝ)..u, (Nat.card (ramificationGroupBook G B t) : ℝ) /
      Nat.card (ramificationGroupBook G B 0)

/-- **Upper numbering.** The **upper numbering** of the ramification groups of $L/K$ is
$G^v = G_{\psi_{L/K}(v)}$ for $v \geq -1$, so $G^{\varphi_{L/K}(u)} = G_u$. A number $v$ is a
break in the upper numbering if $G^v \neq G^{v + \varepsilon}$ for all $\varepsilon > 0$.

In Lean: $\psi_{L/K}$ is the inverse of the increasing function $\varphi_{L/K}$, here
$\psi_{L/K}(v)$ is the least `u` with $v \leq \varphi_{L/K}(u)$. Partial: the breaks in the
upper numbering are left out. -/
@[book "def:lrmg-upper"]
noncomputable def upperRamificationGroupBook (G B : Type*) [Group G] [CommRing B]
    [IsLocalRing B] [MulSemiringAction G B] (v : ℝ) : Set G :=
  ramificationGroupBook G B (sInf {u | v ≤ herbrandBook G B u})

end Math3.T5
