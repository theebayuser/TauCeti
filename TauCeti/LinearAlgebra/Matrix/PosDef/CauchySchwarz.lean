/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic

/-!
# The Cauchy-Schwarz inequality with the inverse of a positive definite matrix

For a positive definite matrix `S` over a linearly ordered field and vectors `w`, `δ`,

  `(w ⬝ᵥ δ) ^ 2 ≤ (w ⬝ᵥ S *ᵥ w) * (δ ⬝ᵥ S⁻¹ *ᵥ δ)`,

with equality, when `δ ≠ 0`, exactly when `w` is a multiple of `S⁻¹ *ᵥ δ`. This is the
Cauchy-Schwarz inequality for the inner product `(x, y) ↦ x ⬝ᵥ S *ᵥ y`, applied to `w` and
`u = S⁻¹ *ᵥ δ`, since `w ⬝ᵥ δ = w ⬝ᵥ S *ᵥ u` and `δ ⬝ᵥ S⁻¹ *ᵥ δ = u ⬝ᵥ S *ᵥ u`.

Equivalently, `δ ⬝ᵥ S⁻¹ *ᵥ δ` is the greatest value of the generalised Rayleigh quotient
`(w ⬝ᵥ δ) ^ 2 / (w ⬝ᵥ S *ᵥ w)` of the rank-one matrix `δ δᵀ` relative to `S` over the nonzero
vectors `w`, and for `δ ≠ 0` the maximizers are the nonzero multiples of `S⁻¹ *ᵥ δ`.

## Main statements

* `Matrix.PosDef.sq_dotProduct_le_mul_dotProduct_inv_mulVec`: the inequality.
* `Matrix.PosDef.sq_dotProduct_eq_mul_dotProduct_inv_mulVec_iff`: its equality case.
* `Matrix.PosDef.isGreatest_sq_dotProduct_div`: the greatest value of the quotient.
* `Matrix.PosDef.sq_dotProduct_div_eq_dotProduct_inv_mulVec_iff`: the maximizers of the quotient.
-/

public section

open Matrix

namespace Matrix.PosDef

section PartialOrder

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [PartialOrder K] [StarRing K]
  {S : Matrix n n K}

/-- A positive definite matrix `S` over a field undoes its inverse: `S *ᵥ (S⁻¹ *ᵥ v) = v`. -/
theorem mulVec_inv_mulVec (hS : S.PosDef) (v : n → K) : S *ᵥ (S⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp hS.isUnit), one_mulVec]

/-- For a positive definite `S` and `v ≠ 0`, the vector `S⁻¹ *ᵥ v` is nonzero. -/
theorem inv_mulVec_ne_zero (hS : S.PosDef) {v : n → K} (hv : v ≠ 0) : S⁻¹ *ᵥ v ≠ 0 :=
  fun h ↦ hv (by rw [← hS.mulVec_inv_mulVec v, h, mulVec_zero])

end PartialOrder

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [StarRing K] {S : Matrix n n K}

/-- **The Cauchy-Schwarz inequality with the inverse matrix.** For a positive definite `S`,
`(w ⬝ᵥ δ) ^ 2 ≤ (w ⬝ᵥ S *ᵥ w) * (δ ⬝ᵥ S⁻¹ *ᵥ δ)`. -/
theorem sq_dotProduct_le_mul_dotProduct_inv_mulVec (hS : S.PosDef) (w δ : n → K) :
    (w ⬝ᵥ δ) ^ 2 ≤ (w ⬝ᵥ S *ᵥ w) * (δ ⬝ᵥ S⁻¹ *ᵥ δ) := by
  cases isEmpty_or_nonempty n
  · simp [dotProduct]
  have := hS.trivialStar
  have h := hS.star_dotProduct_mulVec_mul_le w (S⁻¹ *ᵥ δ)
  simp only [star_trivial, mulVec_inv_mulVec hS] at h
  rwa [dotProduct_comm (S⁻¹ *ᵥ δ), ← sq] at h

/-- **The equality case of the Cauchy-Schwarz inequality with the inverse matrix.** For a
positive definite `S` and `δ ≠ 0`, `(w ⬝ᵥ δ) ^ 2 = (w ⬝ᵥ S *ᵥ w) * (δ ⬝ᵥ S⁻¹ *ᵥ δ)` exactly when
`w` is a multiple of `S⁻¹ *ᵥ δ`. -/
theorem sq_dotProduct_eq_mul_dotProduct_inv_mulVec_iff (hS : S.PosDef) {δ : n → K} (hδ : δ ≠ 0)
    (w : n → K) :
    (w ⬝ᵥ δ) ^ 2 = (w ⬝ᵥ S *ᵥ w) * (δ ⬝ᵥ S⁻¹ *ᵥ δ) ↔ ∃ c : K, w = c • (S⁻¹ *ᵥ δ) := by
  have : Nonempty n := by
    by_contra h
    exact hδ (funext fun i ↦ (h ⟨i⟩).elim)
  set u := S⁻¹ *ᵥ δ
  have hSu : S *ᵥ u = δ := mulVec_inv_mulVec hS δ
  have hu : u ≠ 0 := hS.inv_mulVec_ne_zero hδ
  have := hS.trivialStar
  have hc : 0 < u ⬝ᵥ S *ᵥ u := by simpa using hS.dotProduct_mulVec_pos hu
  -- Both sides are values of the form `B (x, y) = x ⬝ᵥ S *ᵥ y` at `w` and `u`.
  have hδu : δ ⬝ᵥ u = u ⬝ᵥ S *ᵥ u := by rw [hSu, dotProduct_comm]
  rw [hδu, ← hSu]
  constructor
  · intro heq
    refine ⟨(w ⬝ᵥ S *ᵥ u) / (u ⬝ᵥ S *ᵥ u), ?_⟩
    set t := (w ⬝ᵥ S *ᵥ u) / (u ⬝ᵥ S *ᵥ u) with ht
    -- The value of the form at `w - t • u` is `B (w, w) - B (w, u) ^ 2 / B (u, u) = 0`.
    have hzero : (w - t • u) ⬝ᵥ S *ᵥ (w - t • u) = 0 := by
      simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, hS.isHermitian.isSymm.dotProduct_mulVec_comm (x := u)]
      rw [ht]
      field_simp
      linear_combination -heq
    by_contra hne
    have hpos := hS.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    simp only [star_trivial] at hpos
    exact hpos.ne' hzero
  · rintro ⟨c, rfl⟩
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring

/-- **The generalised Rayleigh quotient of a rank-one matrix.** For a positive definite `S` on a
nonempty index type, `δ ⬝ᵥ S⁻¹ *ᵥ δ` is the greatest value of
`(w ⬝ᵥ δ) ^ 2 / (w ⬝ᵥ S *ᵥ w)` over the nonzero vectors `w`. -/
theorem isGreatest_sq_dotProduct_div [Nonempty n] (hS : S.PosDef) (δ : n → K) :
    IsGreatest {r | ∃ w : n → K, w ≠ 0 ∧ (w ⬝ᵥ δ) ^ 2 / (w ⬝ᵥ S *ᵥ w) = r}
      (δ ⬝ᵥ S⁻¹ *ᵥ δ) := by
  have := hS.trivialStar
  have hpos {w : n → K} (hw : w ≠ 0) : 0 < w ⬝ᵥ S *ᵥ w := by
    simpa using hS.dotProduct_mulVec_pos hw
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne δ 0 with rfl | hδ
    · obtain ⟨w, hw⟩ := exists_ne (0 : n → K)
      exact ⟨w, hw, by simp⟩
    refine ⟨S⁻¹ *ᵥ δ, hS.inv_mulVec_ne_zero hδ, ?_⟩
    rw [div_eq_iff (hpos (hS.inv_mulVec_ne_zero hδ)).ne',
      mulVec_inv_mulVec hS, dotProduct_comm δ]
    ring
  · rintro r ⟨w, hw, rfl⟩
    rw [div_le_iff₀' (hpos hw)]
    exact hS.sq_dotProduct_le_mul_dotProduct_inv_mulVec w δ

/-- **The maximizers of the generalised Rayleigh quotient of a rank-one matrix.** For a positive
definite `S` and `δ ≠ 0`, the quotient `(w ⬝ᵥ δ) ^ 2 / (w ⬝ᵥ S *ᵥ w)` equals its
greatest value `δ ⬝ᵥ S⁻¹ *ᵥ δ` exactly when `w` is a nonzero multiple of `S⁻¹ *ᵥ δ`. -/
theorem sq_dotProduct_div_eq_dotProduct_inv_mulVec_iff (hS : S.PosDef) {δ : n → K} (hδ : δ ≠ 0)
    (w : n → K) :
    (w ⬝ᵥ δ) ^ 2 / (w ⬝ᵥ S *ᵥ w) = δ ⬝ᵥ S⁻¹ *ᵥ δ ↔ ∃ c : K, c ≠ 0 ∧ w = c • (S⁻¹ *ᵥ δ) := by
  have : Nonempty n := by
    by_contra h
    exact hδ (funext fun i ↦ (h ⟨i⟩).elim)
  have := hS.trivialStar
  rcases eq_or_ne w 0 with rfl | hw
  · -- At `w = 0` the quotient is `0`, below the value, and `S⁻¹ *ᵥ δ ≠ 0` has no zero multiple.
    have hq : 0 < δ ⬝ᵥ S⁻¹ *ᵥ δ := by simpa using hS.inv.dotProduct_mulVec_pos hδ
    refine ⟨fun h ↦ absurd h (by simpa using hq.ne), fun ⟨c, hc, h⟩ ↦ ?_⟩
    exact absurd (smul_eq_zero.mp h.symm) (not_or.mpr ⟨hc, hS.inv_mulVec_ne_zero hδ⟩)
  have hpos : 0 < w ⬝ᵥ S *ᵥ w := by simpa using hS.dotProduct_mulVec_pos hw
  rw [div_eq_iff hpos.ne', mul_comm, sq_dotProduct_eq_mul_dotProduct_inv_mulVec_iff hS hδ]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun h ↦ hw (by rw [hc, h, zero_smul]), hc⟩, fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩⟩

end Matrix.PosDef
