/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.G3.Ch08Geodesics

/-!
# G3 Curves and Surfaces, Chapter 8: solutions

The solutions of the Lean exercises of Chapter 8 of G3 Curves and Surfaces, stated in
`Math3.Exercises.G3.Ch08Geodesics`. Each proof here is complete.
-/

namespace Math3.Solutions.G3

open InnerProductSpace Math3.Exercises.G3

/-- Solution of the exercise `exr:geo-lean`: the derivative of the inner product is zero by
`HasDerivAt.inner`, so the inner product is constant by `is_const_of_deriv_eq_zero`. For the length,
take square roots with `sq_eq_sq₀`. -/
@[book "exr:geo-lean"]
theorem geoLean : GeoLean := by
  refine ⟨fun v a hv h s t => ?_, fun v w a b hv hw h s t => ?_⟩
  · have hd : ∀ t, HasDerivAt (fun t => inner ℝ (v t) (v t)) (0 : ℝ) t := by
      intro t
      have h1 := (hv t).inner ℝ (hv t)
      rwa [real_inner_comm (v t) (a t), h t, add_zero] at h1
    have hc : inner ℝ (v s) (v s) = inner ℝ (v t) (v t) :=
      is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s t
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hc
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hc
  · have hd : ∀ t, HasDerivAt (fun t => inner ℝ (v t) (w t)) (0 : ℝ) t := by
      intro t
      have h1 := (hv t).inner ℝ (hw t)
      rwa [add_comm, h t] at h1
    exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s t

end Math3.Solutions.G3
