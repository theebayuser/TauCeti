/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Convex.FiniteMean
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.EuclideanLin.DotProduct
import TauCeti.LinearAlgebra.Matrix.PosDef.InvCauchySchwarz

/-!
# Fisher's linear discriminant

A labelled sample is a finite family `z : κ → E × Bool` of feature vectors with Boolean class
labels. For each label `b`, `classCount z b` is the number of points with label `b` and
`classMean z b` is their mean (`0` for an empty class), the mean `TauCeti.finiteMean` of the
subfamily of the points with label `b`.

For features in `EuclideanSpace ℝ ι`, write `mᵦ` for the class means, `δ = m₁ - m₀` for their
difference and `xᵢ` for the features. The within-class scatter matrix is
`S_W = ∑ᵢ (xᵢ - m_{yᵢ}) (xᵢ - m_{yᵢ})ᵀ`, the sum of the scatter matrices of the two classes about
their own means, and Fisher's criterion of a direction `w` is
`J(w) = ⟪w, δ⟫ ^ 2 / ⟪w, S_W w⟫`, the generalised Rayleigh quotient of the between-class matrix
`δ δᵀ` relative to `S_W`.

Fisher's theorem: if `S_W` is positive definite and `ι` is nonempty, the greatest value of `J`
over the nonzero directions is `⟪δ, S_W⁻¹ δ⟫`; if moreover `δ ≠ 0`, a direction `w` attains it
exactly when `w` is a nonzero multiple of `S_W⁻¹ δ`. It is the case `S = S_W` of the
Cauchy-Schwarz inequality `(w ⬝ᵥ δ) ^ 2 ≤ (w ⬝ᵥ S *ᵥ w) * (δ ⬝ᵥ S⁻¹ *ᵥ δ)` for a positive definite
matrix `S` (`Matrix.PosDef.isGreatest_sq_dotProduct_div`).

## Main definitions

* `TauCeti.Statistics.DiscriminantAnalysis.classCount`: the number of points with a label.
* `TauCeti.Statistics.DiscriminantAnalysis.classMean`: the mean of the points with a label.
* `TauCeti.Statistics.DiscriminantAnalysis.withinClassScatter`: the within-class scatter matrix.
* `TauCeti.Statistics.DiscriminantAnalysis.fisherCriterion`: Fisher's criterion.

## Main statements

* `TauCeti.Statistics.DiscriminantAnalysis.isGreatest_fisherCriterion`: the greatest value of
  Fisher's criterion over the nonzero directions is `⟪δ, S_W⁻¹ δ⟫`.
* `TauCeti.Statistics.DiscriminantAnalysis.fisherCriterion_eq_iff`: for `δ ≠ 0`, the
  maximizers are the nonzero multiples of `S_W⁻¹ δ`.
* `TauCeti.Statistics.DiscriminantAnalysis.fisherCriterion_smul`: the criterion depends only on
  the line of the direction.
* `TauCeti.Statistics.DiscriminantAnalysis.posSemidef_withinClassScatter`: `S_W` is positive
  semidefinite, and `TauCeti.Statistics.DiscriminantAnalysis.inner_withinClassScatter` gives its
  bilinear form `⟪v, S_W w⟫ = ∑ᵢ ⟪v, xᵢ - m_{yᵢ}⟫ ⟪w, xᵢ - m_{yᵢ}⟫`.

## References

* Christopher M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006, §4.1.4,
  (4.25)-(4.30), pp. 187-189 (Fisher's criterion and the direction `S_W⁻¹ δ`).
-/

public section

open Finset Matrix
open scoped RealInnerProductSpace

namespace TauCeti.Statistics.DiscriminantAnalysis

variable {κ : Type*} [Fintype κ]

section ClassMean

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The number of sample points with label `b`. -/
def classCount {X : Type*} (z : κ → X × Bool) (b : Bool) : ℕ :=
  #{i | (z i).2 = b}

/-- Unfolding lemma for `classCount`. -/
theorem classCount_def {X : Type*} (z : κ → X × Bool) (b : Bool) :
    classCount z b = #{i | (z i).2 = b} :=
  (rfl)

/-- The mean of the sample points with label `b`: the mean of the subfamily of the points with
label `b`. It is `0` when no point has label `b`. -/
noncomputable def classMean (z : κ → E × Bool) (b : Bool) : E :=
  finiteMean ℝ fun i : {i // (z i).2 = b} ↦ (z i).1

/-- Unfolding lemma for `classMean`. -/
theorem classMean_def (z : κ → E × Bool) (b : Bool) :
    classMean z b = finiteMean ℝ fun i : {i // (z i).2 = b} ↦ (z i).1 :=
  (rfl)

/-- The mean of the points with label `b` is `(classCount z b)⁻¹` times their sum. -/
theorem classMean_eq_inv_smul_sum (z : κ → E × Bool) (b : Bool) :
    classMean z b = (classCount z b : ℝ)⁻¹ • ∑ i with (z i).2 = b, (z i).1 := by
  rw [classMean_def, finiteMean_eq_inv_smul_sum, Fintype.card_subtype, classCount_def,
    Finset.sum_subtype (p := fun i ↦ (z i).2 = b) _ (fun i ↦ by simp) (fun i ↦ (z i).1)]

/-- Every sample point has one of the two labels: `n₁ + n₀ = n`. -/
theorem classCount_true_add_classCount_false {X : Type*} (z : κ → X × Bool) :
    classCount z true + classCount z false = Fintype.card κ := by
  simpa [classCount_def] using
    Finset.card_filter_add_card_filter_not (s := univ) (fun i ↦ (z i).2 = true)

/-- The points with label `b` sum to `classCount z b` times their mean. -/
theorem sum_subtype_eq_classCount_smul_classMean (z : κ → E × Bool) (b : Bool) :
    ∑ i : {i // (z i).2 = b}, (z i).1 = (classCount z b : ℝ) • classMean z b := by
  rw [classMean_def, sum_eq_card_smul_finiteMean (R := ℝ), Fintype.card_subtype, classCount_def]

/-- The sum of all sample points is `n₁ m₁ + n₀ m₀`. -/
theorem sum_eq_classCount_smul_classMean_add (z : κ → E × Bool) :
    ∑ i, (z i).1 = (classCount z true : ℝ) • classMean z true +
      (classCount z false : ℝ) • classMean z false := by
  rw [← Fintype.sum_fiberwise (fun i ↦ (z i).2), Fintype.sum_bool,
    sum_subtype_eq_classCount_smul_classMean, sum_subtype_eq_classCount_smul_classMean]

/-- The deviations of the points with label `b` from their mean sum to `0`. -/
theorem sum_subtype_sub_classMean (z : κ → E × Bool) (b : Bool) :
    ∑ i : {i // (z i).2 = b}, ((z i).1 - classMean z b) = 0 :=
  sum_sub_finiteMean _

end ClassMean

variable {ι : Type*}

/-- The within-class scatter matrix `S_W = ∑ᵢ (xᵢ - m_{yᵢ}) (xᵢ - m_{yᵢ})ᵀ` of a labelled sample,
where `m_{yᵢ}` is the mean of the class of the point `xᵢ`: the sum of the scatter matrices of
the two classes about their own means. -/
noncomputable def withinClassScatter (z : κ → EuclideanSpace ℝ ι × Bool) : Matrix ι ι ℝ :=
  ∑ i, vecMulVec ((z i).1 - classMean z (z i).2).ofLp ((z i).1 - classMean z (z i).2).ofLp

/-- Unfolding lemma for `withinClassScatter`. -/
theorem withinClassScatter_def (z : κ → EuclideanSpace ℝ ι × Bool) :
    withinClassScatter z =
      ∑ i, vecMulVec ((z i).1 - classMean z (z i).2).ofLp ((z i).1 - classMean z (z i).2).ofLp :=
  (rfl)

/-- The within-class scatter matrix is positive semidefinite. -/
theorem posSemidef_withinClassScatter (z : κ → EuclideanSpace ℝ ι × Bool) :
    (withinClassScatter z).PosSemidef := by
  rw [withinClassScatter_def]
  exact posSemidef_sum _ fun i _ ↦ by
    simpa using posSemidef_vecMulVec_self_star ((z i).1 - classMean z (z i).2).ofLp

variable [Fintype ι] [DecidableEq ι]

/-- The bilinear form of the within-class scatter matrix:
`⟪v, S_W w⟫ = ∑ᵢ ⟪v, xᵢ - m_{yᵢ}⟫ ⟪w, xᵢ - m_{yᵢ}⟫`. -/
theorem inner_withinClassScatter (z : κ → EuclideanSpace ℝ ι × Bool) (v w : EuclideanSpace ℝ ι) :
    ⟪v, (withinClassScatter z).toEuclideanLin w⟫ =
      ∑ i, ⟪v, (z i).1 - classMean z (z i).2⟫ * ⟪w, (z i).1 - classMean z (z i).2⟫ := by
  simp [withinClassScatter_def, EuclideanSpace.inner_eq_star_dotProduct, vecMulVec_mulVec,
    dotProduct_sum, dotProduct_comm]

/-- Fisher's criterion `J(w) = ⟪w, m₁ - m₀⟫ ^ 2 / ⟪w, S_W w⟫` of a direction `w`, where `m₁` and
`m₀` are the means of the classes `true` and `false` and `S_W` is the within-class scatter
matrix: the generalised Rayleigh quotient of the between-class matrix `(m₁ - m₀) (m₁ - m₀)ᵀ`
relative to `S_W`. -/
noncomputable def fisherCriterion (z : κ → EuclideanSpace ℝ ι × Bool) (w : EuclideanSpace ℝ ι) :
    ℝ :=
  ⟪w, classMean z true - classMean z false⟫ ^ 2 / ⟪w, (withinClassScatter z).toEuclideanLin w⟫

/-- Unfolding lemma for `fisherCriterion`. -/
theorem fisherCriterion_def (z : κ → EuclideanSpace ℝ ι × Bool) (w : EuclideanSpace ℝ ι) :
    fisherCriterion z w =
      ⟪w, classMean z true - classMean z false⟫ ^ 2 /
        ⟪w, (withinClassScatter z).toEuclideanLin w⟫ :=
  (rfl)

/-- Fisher's criterion in coordinates:
`J(w) = (w ⬝ᵥ (m₁ - m₀)) ^ 2 / (w ⬝ᵥ S_W *ᵥ w)`. -/
theorem fisherCriterion_eq_dotProduct (z : κ → EuclideanSpace ℝ ι × Bool)
    (w : EuclideanSpace ℝ ι) :
    fisherCriterion z w =
      (w.ofLp ⬝ᵥ (classMean z true - classMean z false).ofLp) ^ 2 /
        (w.ofLp ⬝ᵥ withinClassScatter z *ᵥ w.ofLp) := by
  rw [fisherCriterion_def, inner_toEuclideanLin_eq_star_dotProduct_mulVec,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Fisher's criterion depends only on the line of the direction:
`J(c • w) = J(w)` for `c ≠ 0`. -/
theorem fisherCriterion_smul (z : κ → EuclideanSpace ℝ ι × Bool) {c : ℝ} (hc : c ≠ 0)
    (w : EuclideanSpace ℝ ι) : fisherCriterion z (c • w) = fisherCriterion z w := by
  simp only [fisherCriterion_def, map_smul, real_inner_smul_left, real_inner_smul_right]
  rw [mul_pow, ← mul_assoc, ← sq, mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- **Fisher's linear discriminant, the value.** If the within-class scatter matrix `S_W` is
positive definite and `ι` is nonempty, the greatest value of Fisher's criterion over the nonzero
directions is `⟪δ, S_W⁻¹ δ⟫`, where `δ = m₁ - m₀` is the difference of the class means. -/
theorem isGreatest_fisherCriterion [Nonempty ι] (z : κ → EuclideanSpace ℝ ι × Bool)
    (hS : (withinClassScatter z).PosDef) :
    IsGreatest {r : ℝ | ∃ w : EuclideanSpace ℝ ι, w ≠ 0 ∧ fisherCriterion z w = r}
      ⟪classMean z true - classMean z false,
        (withinClassScatter z)⁻¹.toEuclideanLin (classMean z true - classMean z false)⟫ := by
  obtain ⟨⟨w, hw, hwr⟩, hub⟩ :=
    hS.isGreatest_sq_dotProduct_div (classMean z true - classMean z false).ofLp
  rw [inner_toEuclideanLin_eq_star_dotProduct_mulVec, star_trivial]
  refine ⟨⟨WithLp.toLp 2 w, by simpa using hw, by rwa [fisherCriterion_eq_dotProduct]⟩, ?_⟩
  rintro r ⟨w, hw, rfl⟩
  rw [fisherCriterion_eq_dotProduct]
  exact hub ⟨w.ofLp, by simpa using hw, rfl⟩

/-- **Fisher's linear discriminant, the maximizers.** If the within-class scatter matrix `S_W` is
positive definite and the class means differ, `δ = m₁ - m₀ ≠ 0`, a direction `w`
attains the greatest value `⟪δ, S_W⁻¹ δ⟫` of Fisher's criterion exactly when `w` is a nonzero
multiple of `S_W⁻¹ δ`. -/
theorem fisherCriterion_eq_iff (z : κ → EuclideanSpace ℝ ι × Bool)
    (hS : (withinClassScatter z).PosDef) (hδ : classMean z true - classMean z false ≠ 0)
    (w : EuclideanSpace ℝ ι) :
    fisherCriterion z w = ⟪classMean z true - classMean z false,
        (withinClassScatter z)⁻¹.toEuclideanLin (classMean z true - classMean z false)⟫ ↔
      ∃ c : ℝ, c ≠ 0 ∧ w = c • (withinClassScatter z)⁻¹.toEuclideanLin
        (classMean z true - classMean z false) := by
  rw [fisherCriterion_eq_dotProduct, inner_toEuclideanLin_eq_star_dotProduct_mulVec, star_trivial,
    hS.sq_dotProduct_div_eq_dotProduct_inv_mulVec_iff (by rwa [ne_eq, WithLp.ofLp_eq_zero])]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rw [← (WithLp.ofLp_injective 2).eq_iff, WithLp.ofLp_smul, Matrix.ofLp_toLpLin]

end TauCeti.Statistics.DiscriminantAnalysis
