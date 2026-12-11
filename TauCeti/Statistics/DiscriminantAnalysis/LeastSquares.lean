/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.DiscriminantAnalysis.Fisher
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.PosDef.CauchySchwarz

/-!
# Fisher's direction from least squares

Let `z : κ → EuclideanSpace ℝ ι × Bool` be a labelled sample of `n` points with `n₁` points of
label `true` and `n₀` points of label `false`, both positive, class means `m₁`, `m₀`, mean `m`
of all points, `δ = m₁ - m₀`, and positive definite within-class scatter matrix `S_W`. Code the
targets as `tᵢ = n / n₁` for label `true` and `tᵢ = -n / n₀` for label `false`. Then the pair
`(w, w₀)` minimizes the sum of squares `∑ᵢ (⟪w, xᵢ⟫ + w₀ - tᵢ) ^ 2` exactly when
`w = c S_W⁻¹ δ` with `c = n / (1 + (n₀ n₁ / n) ⟪δ, S_W⁻¹ δ⟫)` and `w₀ = -⟪w, m⟫`. So the
least-squares direction is Fisher's direction `S_W⁻¹ δ`.

The proof checks that the explicit pair `(w⋆, w₀⋆)` satisfies the normal equations, that is,
the residuals `rᵢ` satisfy `∑ᵢ rᵢ (⟪v, xᵢ⟫ + v₀) = 0` for all `(v, v₀)`. Then the objective at
`(w⋆ + v, w₀⋆ + v₀)` exceeds its value at `(w⋆, w₀⋆)` by `∑ᵢ (⟪v, xᵢ⟫ + v₀) ^ 2`. This sum is `0`
only if `⟪v, xᵢ - m_{yᵢ}⟫ = 0` for all `i`, that is `⟪v, S_W v⟫ = 0`, so `v = 0` and `v₀ = 0`.

## Main statements

* `TauCeti.Statistics.DiscriminantAnalysis.leastSquares_isMin_iff`: the minimizers of the
  least-squares objective.

## References

* Christopher M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006, §4.1.5,
  (4.31)-(4.38), pp. 189-190 (the relation of least squares to Fisher's direction).
-/

public section

open Finset Matrix
open scoped RealInnerProductSpace

namespace TauCeti.Statistics.DiscriminantAnalysis

variable {κ ι : Type*} [Fintype κ]

/-- A sum of terms `g yᵢ * Fᵢ` regrouped by the label `yᵢ`. -/
private theorem sum_mul_eq_sum_bool (z : κ → EuclideanSpace ℝ ι × Bool) (g : Bool → ℝ)
    (F : κ → ℝ) :
    ∑ i, g (z i).2 * F i = ∑ b, g b * ∑ i : {i // (z i).2 = b}, F i := by
  rw [← Fintype.sum_fiberwise (fun i ↦ (z i).2)]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [i.property]

variable [Fintype ι]

/-- The sum of `⟪d, xᵢ⟫ + d₀` over the points with label `b` is `n_b (⟪d, m_b⟫ + d₀)`. -/
private theorem sum_subtype_inner_add (z : κ → EuclideanSpace ℝ ι × Bool) (b : Bool)
    (d : EuclideanSpace ℝ ι) (d₀ : ℝ) :
    ∑ i : {i // (z i).2 = b}, (⟪d, (z i).1⟫ + d₀) =
      classCount z b * (⟪d, classMean z b⟫ + d₀) := by
  rw [sum_add_distrib, ← inner_sum, sum_subtype_eq_classCount_smul_classMean, inner_smul_right,
    sum_const, card_univ, Fintype.card_subtype, ← classCount_def, nsmul_eq_mul]
  ring

/-- Deviations from the class means sum to `0` against any function of the label. -/
private theorem sum_mul_inner_sub_classMean (z : κ → EuclideanSpace ℝ ι × Bool) (g : Bool → ℝ)
    (w : EuclideanSpace ℝ ι) :
    ∑ i, g (z i).2 * ⟪w, (z i).1 - classMean z (z i).2⟫ = 0 := by
  rw [← Fintype.sum_fiberwise (fun i ↦ (z i).2)]
  refine sum_eq_zero fun b _ ↦ ?_
  have h (i : {i // (z i).2 = b}) : g (z i).2 * ⟪w, (z i).1 - classMean z (z i).2⟫ =
      g b * ⟪w, (z i).1 - classMean z b⟫ := by rw [i.property]
  rw [sum_congr rfl fun i _ ↦ h i, ← mul_sum, ← inner_sum, sum_subtype_sub_classMean,
    inner_zero_right, mul_zero]

omit [Fintype ι] in
/-- The sum of all points is `n₁ m₁ + n₀ m₀`. -/
private theorem sum_eq_classCount_smul_add (z : κ → EuclideanSpace ℝ ι × Bool) :
    ∑ i, (z i).1 = (classCount z true : ℝ) • classMean z true +
      (classCount z false : ℝ) • classMean z false := by
  rw [← Fintype.sum_fiberwise (fun i ↦ (z i).2), Fintype.sum_bool,
    sum_subtype_eq_classCount_smul_classMean, sum_subtype_eq_classCount_smul_classMean]

/-- If `⟪d, xᵢ⟫ + d₀ = 0` for every sample point and `S_W` is positive definite, then `d = 0`. -/
private theorem eq_zero_of_forall_inner_add_eq_zero (z : κ → EuclideanSpace ℝ ι × Bool)
    (hS : (withinClassScatter z).PosDef) {d : EuclideanSpace ℝ ι} {d₀ : ℝ}
    (h : ∀ i, ⟪d, (z i).1⟫ + d₀ = 0) : d = 0 := by
  classical
  -- The class means satisfy the same equation, so `⟪d, xᵢ - m_{yᵢ}⟫ = 0` for every `i`.
  have hdev (i : κ) : ⟪d, (z i).1 - classMean z (z i).2⟫ = 0 := by
    have hpos : (0 : ℝ) < classCount z (z i).2 := by
      rw [Nat.cast_pos, classCount_def, card_pos]
      exact ⟨i, by simp⟩
    have hsum := sum_subtype_inner_add z (z i).2 d d₀
    rw [sum_eq_zero fun (j : {j // (z j).2 = (z i).2}) _ ↦ h j] at hsum
    have hmean : ⟪d, classMean z (z i).2⟫ + d₀ = 0 :=
      (mul_eq_zero.mp hsum.symm).resolve_left hpos.ne'
    rw [inner_sub_right]
    linarith [h i]
  have hzero : d.ofLp ⬝ᵥ withinClassScatter z *ᵥ d.ofLp = 0 := by
    have h := inner_withinClassScatter z d d
    simp only [hdev, zero_mul, sum_const_zero] at h
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h
  by_contra hd
  have hpos := hS.dotProduct_mulVec_pos (x := d.ofLp) (by rwa [ne_eq, WithLp.ofLp_eq_zero])
  simp only [star_trivial] at hpos
  exact hpos.ne' hzero

variable [DecidableEq ι]

/-- **The normal equations.** If `S_W w = c δ` and `n c + n₀ n₁ ⟪w, δ⟫ = n ^ 2`, the residuals
`rᵢ = ⟪w, xᵢ⟫ - ⟪w, m⟫ - tᵢ` of the pair `(w, -⟪w, m⟫)` satisfy `∑ᵢ rᵢ (⟪d, xᵢ⟫ + d₀) = 0`. -/
private theorem sum_residual_mul_eq_zero (z : κ → EuclideanSpace ℝ ι × Bool)
    (h₀ : 0 < classCount z false) (h₁ : 0 < classCount z true) {w : EuclideanSpace ℝ ι} {c : ℝ}
    (hw : (withinClassScatter z).toEuclideanLin w = c • (classMean z true - classMean z false))
    (hc : (Fintype.card κ : ℝ) * c + classCount z false * classCount z true *
      ⟪w, classMean z true - classMean z false⟫ = (Fintype.card κ : ℝ) ^ 2)
    (d : EuclideanSpace ℝ ι) (d₀ : ℝ) :
    ∑ i, (⟪w, (z i).1⟫ + -⟪w, finiteMean ℝ fun i ↦ (z i).1⟫ -
      cond (z i).2 ((Fintype.card κ : ℝ) / classCount z true)
        (-(Fintype.card κ : ℝ) / classCount z false)) * (⟪d, (z i).1⟫ + d₀) = 0 := by
  set n : ℝ := (Fintype.card κ : ℝ) with hn_def
  set n₁ : ℝ := (classCount z true : ℝ)
  set n₀ : ℝ := (classCount z false : ℝ)
  set M := ⟪w, finiteMean ℝ fun i ↦ (z i).1⟫ with hM_def
  have hn : n = n₁ + n₀ := by
    rw [hn_def, ← classCount_true_add_classCount_false z, Nat.cast_add]
  have hn₁ : n₁ ≠ 0 := Nat.cast_ne_zero.mpr h₁.ne'
  have hn₀ : n₀ ≠ 0 := Nat.cast_ne_zero.mpr h₀.ne'
  have hnpos : n ≠ 0 := by rw [hn]; positivity
  -- Split each residual into the deviation from the class mean and a function of the label.
  have hsplit (i : κ) : (⟪w, (z i).1⟫ + -M - cond (z i).2 (n / n₁) (-n / n₀)) *
      (⟪d, (z i).1⟫ + d₀) =
      ⟪d, (z i).1 - classMean z (z i).2⟫ * ⟪w, (z i).1 - classMean z (z i).2⟫ +
      (⟪d, classMean z (z i).2⟫ + d₀) * ⟪w, (z i).1 - classMean z (z i).2⟫ +
      (⟪w, classMean z (z i).2⟫ - M - cond (z i).2 (n / n₁) (-n / n₀)) *
        (⟪d, (z i).1⟫ + d₀) := by
    simp only [inner_sub_right]
    ring
  have hdev := sum_mul_inner_sub_classMean z (fun b ↦ ⟪d, classMean z b⟫ + d₀) w
  have hlab := sum_mul_eq_sum_bool z (fun b ↦ ⟪w, classMean z b⟫ - M - cond b (n / n₁) (-n / n₀))
    (fun i ↦ ⟪d, (z i).1⟫ + d₀)
  rw [sum_congr rfl fun i _ ↦ hsplit i, sum_add_distrib, sum_add_distrib,
    ← inner_withinClassScatter, hw, hdev, hlab, Fintype.sum_bool, sum_subtype_inner_add,
    sum_subtype_inner_add]
  -- The mean of all points is `(n₁ m₁ + n₀ m₀) / n`.
  have hM : n * M = n₁ * ⟪w, classMean z true⟫ + n₀ * ⟪w, classMean z false⟫ := by
    rw [hM_def, finiteMean_eq_inv_smul_sum, sum_eq_classCount_smul_add, real_inner_smul_right,
      inner_add_right, real_inner_smul_right, real_inner_smul_right, ← hn_def,
      mul_inv_cancel_left₀ hnpos]
  have hn₁' : n / n₁ * n₁ = n := div_mul_cancel₀ n hn₁
  have hn₀' : n / n₀ * n₀ = n := div_mul_cancel₀ n hn₀
  simp only [real_inner_smul_right, inner_sub_right, Bool.cond_true, Bool.cond_false] at hc ⊢
  apply mul_left_cancel₀ hnpos
  linear_combination (⟪d, classMean z true⟫ - ⟪d, classMean z false⟫) * hc -
    (n₁ * (⟪d, classMean z true⟫ + d₀) + n₀ * (⟪d, classMean z false⟫ + d₀)) * hM +
    (n₁ * ⟪w, classMean z true⟫ * (⟪d, classMean z true⟫ + d₀) +
      n₀ * ⟪w, classMean z false⟫ * (⟪d, classMean z false⟫ + d₀)) * hn -
    n * (⟪d, classMean z true⟫ + d₀) * hn₁' + n * (⟪d, classMean z false⟫ + d₀) * hn₀'

omit [DecidableEq ι] in
/-- **The objective about a solution of the normal equations.** If the residuals
`rᵢ = ⟪w, xᵢ⟫ - M - tᵢ` satisfy `∑ᵢ rᵢ (⟪d, xᵢ⟫ + d₀) = 0` for all `(d, d₀)`, the objective at
`(v, v₀)` is its value at `(w, -M)` plus `∑ᵢ (⟪v - w, xᵢ⟫ + v₀ + M) ^ 2`. -/
private theorem sum_sq_eq_add_sum_sq (z : κ → EuclideanSpace ℝ ι × Bool) (t : κ → ℝ)
    {w : EuclideanSpace ℝ ι} {M : ℝ}
    (hres : ∀ (d : EuclideanSpace ℝ ι) (d₀ : ℝ),
      ∑ i, (⟪w, (z i).1⟫ + -M - t i) * (⟪d, (z i).1⟫ + d₀) = 0)
    (v : EuclideanSpace ℝ ι) (v₀ : ℝ) :
    ∑ i, (⟪v, (z i).1⟫ + v₀ - t i) ^ 2 = ∑ i, (⟪w, (z i).1⟫ + -M - t i) ^ 2 +
      ∑ i, (⟪v - w, (z i).1⟫ + (v₀ + M)) ^ 2 := by
  have hterm (i : κ) : (⟪v, (z i).1⟫ + v₀ - t i) ^ 2 = (⟪w, (z i).1⟫ + -M - t i) ^ 2 +
      2 * ((⟪w, (z i).1⟫ + -M - t i) * (⟪v - w, (z i).1⟫ + (v₀ + M))) +
      (⟪v - w, (z i).1⟫ + (v₀ + M)) ^ 2 := by
    rw [inner_sub_left]
    ring
  rw [sum_congr rfl fun i _ ↦ hterm i, sum_add_distrib, sum_add_distrib, ← mul_sum,
    hres (v - w) (v₀ + M), mul_zero, add_zero]

/-- **Fisher's direction is the least-squares direction.** Suppose both classes are nonempty and
the within-class scatter matrix `S_W` is positive definite, and code the targets as `n / n₁` for
the label `true` and `-n / n₀` for the label `false`. Then `(w, w₀)` minimizes
`∑ᵢ (⟪w, xᵢ⟫ + w₀ - tᵢ) ^ 2` over all pairs exactly when `w = c S_W⁻¹ δ` with
`c = n / (1 + (n₀ n₁ / n) ⟪δ, S_W⁻¹ δ⟫)` and `w₀ = -⟪w, m⟫`, where `δ = m₁ - m₀` and `m` is the
mean of all sample points. -/
theorem leastSquares_isMin_iff (z : κ → EuclideanSpace ℝ ι × Bool)
    (h₀ : 0 < classCount z false) (h₁ : 0 < classCount z true)
    (hS : (withinClassScatter z).PosDef) (w : EuclideanSpace ℝ ι) (w₀ : ℝ) :
    (∀ (v : EuclideanSpace ℝ ι) (v₀ : ℝ),
        ∑ i, (⟪w, (z i).1⟫ + w₀ - cond (z i).2 ((Fintype.card κ : ℝ) / classCount z true)
          (-(Fintype.card κ : ℝ) / classCount z false)) ^ 2 ≤
        ∑ i, (⟪v, (z i).1⟫ + v₀ - cond (z i).2 ((Fintype.card κ : ℝ) / classCount z true)
          (-(Fintype.card κ : ℝ) / classCount z false)) ^ 2) ↔
      w = ((Fintype.card κ : ℝ) / (1 + (classCount z false : ℝ) * classCount z true /
          Fintype.card κ * ⟪classMean z true - classMean z false,
            (withinClassScatter z)⁻¹.toEuclideanLin (classMean z true - classMean z false)⟫)) •
          (withinClassScatter z)⁻¹.toEuclideanLin (classMean z true - classMean z false) ∧
        w₀ = -⟪w, finiteMean ℝ fun i ↦ (z i).1⟫ := by
  set δ := classMean z true - classMean z false
  set u := (withinClassScatter z)⁻¹.toEuclideanLin δ
  set n : ℝ := (Fintype.card κ : ℝ) with hn_def
  set K : ℝ := (classCount z false : ℝ) * classCount z true
  set c := n / (1 + K / n * ⟪δ, u⟫)
  set t : κ → ℝ := fun i ↦ cond (z i).2 (n / classCount z true) (-n / classCount z false)
  set m := finiteMean ℝ fun i ↦ (z i).1
  have hnpos : 0 < n := by
    rw [hn_def, ← classCount_true_add_classCount_false z, Nat.cast_pos]
    omega
  have hq : 0 ≤ ⟪δ, u⟫ := by
    have := hS.inv.posSemidef.dotProduct_mulVec_nonneg δ.ofLp
    simpa [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using this
  have hden : 0 < 1 + K / n * ⟪δ, u⟫ := by positivity
  -- The candidate `(c • u, -⟪c • u, m⟫)` satisfies the normal equations.
  have hSu : (withinClassScatter z).toEuclideanLin (c • u) = c • δ := by
    rw [map_smul]
    congr 1
    exact (WithLp.ofLp_injective 2) (by simp [u, hS.mulVec_inv_mulVec])
  have hc : n * c + K * ⟪c • u, δ⟫ = n ^ 2 := by
    have hcd : c * (1 + K / n * ⟪δ, u⟫) = n := div_mul_cancel₀ _ hden.ne'
    have hKn : K / n * n = K := div_mul_cancel₀ _ hnpos.ne'
    rw [real_inner_smul_left, real_inner_comm]
    linear_combination n * hcd - c * ⟪δ, u⟫ * hKn
  have hres := sum_residual_mul_eq_zero z h₀ h₁ hSu hc
  have hexp := sum_sq_eq_add_sum_sq z t hres
  constructor
  · intro hmin
    have hle := hmin (c • u) (-⟪c • u, m⟫)
    rw [hexp w w₀] at hle
    have hzero : ∀ i, ⟪w - c • u, (z i).1⟫ + (w₀ + ⟪c • u, m⟫) = 0 := by
      have hsum : ∑ i, (⟪w - c • u, (z i).1⟫ + (w₀ + ⟪c • u, m⟫)) ^ 2 = 0 :=
        le_antisymm (by linarith) (sum_nonneg fun i _ ↦ sq_nonneg _)
      intro i
      exact pow_eq_zero_iff two_ne_zero |>.mp
        ((sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp hsum i (mem_univ i))
    have hw : w = c • u := sub_eq_zero.mp (eq_zero_of_forall_inner_add_eq_zero z hS hzero)
    rw [classCount_def, card_pos] at h₁
    obtain ⟨i, -⟩ := h₁
    refine ⟨hw, ?_⟩
    have hi := hzero i
    rw [hw, sub_self, inner_zero_left, zero_add] at hi
    rw [hw]
    linarith
  · rintro ⟨rfl, rfl⟩ v v₀
    rw [hexp v v₀]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ ↦ sq_nonneg _)

end TauCeti.Statistics.DiscriminantAnalysis
