/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Math3.Core

/-!
# A10 Homological Algebra, Chapter 10: the Grothendieck spectral sequence

This file states the chapter on the Grothendieck spectral sequence and its uses. It covers:

* the inflation-restriction sequence in degree one.

Not stated here: hyperderived functors and Cartan-Eilenberg resolutions, the two spectral
sequences of a complex, the Grothendieck spectral sequence and its low corner, the spectral
sequence of Lyndon, Hochschild and Serre, coprime orders, the transgression, Hopf's formula,
the Leray spectral sequence, Cech cohomology and its comparison with derived functors, and
Brauer groups in a tower. The handbook gives the reasons.

Each declaration that carries a statement of the book quotes it in its docstring and has the
attribute `@[book "<label>"]` with the label of the book.
-/

universe u

open CategoryTheory groupCohomology

namespace Math3.A10

/-- **Inflation-restriction sequence.** Let $n \geq 1$, and let $H^q(N, A) = 0$ for
$0 < q < n$. Then
$0 \to H^n(Q, A^N) \to H^n(G, A) \to H^n(N, A)^Q \to H^{n+1}(Q, A^N) \to H^{n+1}(G, A)$
is exact. In particular this holds for $n = 1$ without a condition on $A$.

In Lean: Mathlib's `groupCohomology.H1InfRes`, the short complex
$H^1(G/N, A^N) \to H^1(G, A) \to H^1(N, A)$, with `H1InfRes_exact` and the instance that the
inflation is a monomorphism. Partial: only the case $n = 1$ and its first three terms, and the
image of the restriction in the invariants of $Q$ is not stated. -/
@[book "cor:grss-inflation-restriction"]
theorem grss_inflation_restriction {k G : Type u} [CommRing k] [Group G] (A : Rep k G)
    (S : Subgroup G) [S.Normal] :
    Mono (H1InfRes A S).f ∧ (H1InfRes A S).Exact :=
  ⟨inferInstance, H1InfRes_exact A S⟩

end Math3.A10
