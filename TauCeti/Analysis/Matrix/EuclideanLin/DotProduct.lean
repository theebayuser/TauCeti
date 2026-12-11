/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The inner product with the image of a matrix in coordinates

For a matrix `A` acting on Euclidean space through `Matrix.toEuclideanLin`, the inner product
`⟪x, A y⟫` is the coordinate expression `star x ⬝ᵥ A *ᵥ y`. For a real matrix this is
`x ⬝ᵥ A *ᵥ y`, the bilinear form of `A`.

## Main results

* `Matrix.inner_toEuclideanLin_eq_star_dotProduct_mulVec`: `⟪x, A y⟫ = star x ⬝ᵥ A *ᵥ y`.
-/

public section

open scoped InnerProductSpace

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The inner product with the image of a matrix on Euclidean space, in coordinates:
`⟪x, A y⟫ = star x ⬝ᵥ A *ᵥ y`. -/
theorem inner_toEuclideanLin_eq_star_dotProduct_mulVec (A : Matrix m n 𝕜)
    (x : EuclideanSpace 𝕜 m) (y : EuclideanSpace 𝕜 n) :
    ⟪x, A.toEuclideanLin y⟫_𝕜 = star x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toLpLin, dotProduct_comm]

end Matrix
