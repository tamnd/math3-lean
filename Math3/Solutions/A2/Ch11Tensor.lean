/-
Copyright (c) 2026 Duc-Tam Nguyen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Duc-Tam Nguyen
-/
import Math3.Exercises.A2.Ch11Tensor

/-!
# A2 Advanced Linear Algebra, Chapter 11: solutions

The solutions of the Lean exercises of Chapter 11 of A2 Advanced Linear Algebra, stated in
`Math3.Exercises.A2.Ch11Tensor`. Each proof here is complete.
-/

namespace Math3.Solutions.A2

open scoped TensorProduct Kronecker
open Math3.Exercises.A2

/-- Solution of the exercise `exr:tp-lean-finrank`: `finrank` of a tensor product is the product
of the two values of `finrank`, and these are `2` and `3`. This checks the formula
`dim (V ⊗ W) = dim V · dim W` of the book in one case, but not that the tensors `e_i ⊗ f_j`
form a basis. -/
@[book "exr:tp-lean-finrank"]
theorem tpLeanFinrank : TpLeanFinrank := by
  rw [TpLeanFinrank, Module.finrank_tensorProduct, Module.finrank_fin_fun,
    Module.finrank_fin_fun]

/-- Solution of the exercise `exr:tp-lean-trace`: the diagonal entries of `A ⊗ₖ B` are the
products `a_ii b_kk`, and the sum over the pairs `(i, k)` splits as a product of two sums. -/
@[book "exr:tp-lean-trace"]
theorem tpLeanTrace : TpLeanTrace := by
  intro R m n _ _ _ A B
  simp only [Matrix.trace, Matrix.diag, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]

end Math3.Solutions.A2
