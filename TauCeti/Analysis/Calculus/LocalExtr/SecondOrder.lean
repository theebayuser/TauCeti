/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.SecondOrderExpansion

/-!
# The second-order necessary condition on a set

Let `f` be a real function on a real normed space with a local minimum on a set `s` at `x`. If
`f` is differentiable near `x` and stationary at `x`, `fderiv ℝ f x = 0`, then its Hessian is
nonnegative along every direction `y` of the tangent cone `posTangentConeAt s x`:
`0 ≤ fderiv ℝ (fderiv ℝ f) x y y`. For `s` the whole space this is the usual second-order
necessary condition at an unconstrained local minimum.

The hypothesis that the full derivative vanishes is needed: on the half line `s = [0, ∞)` the
function `f t = t - t ^ 2` has a local minimum on `s` at `0`, with `fderiv ℝ f 0 1 = 1` and
negative second derivative.

## Main statements

* `IsLocalMinOn.fderiv_fderiv_self_nonneg_of_mem_posTangentConeAt`: the Hessian of a stationary
  local minimizer on `s` is nonnegative along the tangent cone of `s`.

## Implementation notes

A tangent direction `y` is the limit of `c n • d n` with `x + d n ∈ s` and `d n → 0`. The
second-order Taylor expansion with Peano remainder
(`TauCeti.isLittleO_sub_taylor_two_of_hasFDerivAt`) gives
`c n ^ 2 * (f (x + d n) - f x) = 2⁻¹ * H (c n • d n) (c n • d n) + o(1)`, where `H` is the
Hessian of `f` at `x`, and the left side is eventually nonnegative.
-/

public section

open Filter Asymptotics
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {s : Set E} {x y : E}

/-- **Second-order necessary condition on a set.** If `f` has a local minimum on `s` at `x`, is
differentiable near `x` and has `fderiv ℝ f x = 0`, then `0 ≤ fderiv ℝ (fderiv ℝ f) x y y` for
every `y` in the tangent cone of `s` at `x`. -/
theorem IsLocalMinOn.fderiv_fderiv_self_nonneg_of_mem_posTangentConeAt
    (hmin : IsLocalMinOn f s x) (hf : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z)
    (hfx : fderiv ℝ f x = 0) (hy : y ∈ posTangentConeAt s x) :
    0 ≤ fderiv ℝ (fderiv ℝ f) x y y := by
  -- Where `fderiv ℝ f` is not differentiable at `x`, the Hessian is `0` by convention.
  by_cases hD : DifferentiableAt ℝ (fderiv ℝ f) x
  swap
  · simp [fderiv_zero_of_not_differentiableAt hD]
  set H := fderiv ℝ (fderiv ℝ f) x
  obtain ⟨α, l, hl, c, d, hd0, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hy
  have hxd : Tendsto (fun n ↦ x + d n) l (𝓝 x) := by
    simpa using tendsto_const_nhds.add hd0
  have hcd' : Tendsto (fun n ↦ (c n : ℝ) • d n) l (𝓝 y) := by
    simpa only [NNReal.smul_def] using hcd
  -- The Taylor remainder at `x + d n` is `o(‖d n‖ ^ 2)`.
  have hR : (fun n ↦ f (x + d n) - f x - 2⁻¹ * H (d n) (d n)) =o[l] fun n ↦ ‖d n‖ ^ 2 := by
    simpa only [Function.comp_def, add_sub_cancel_left, hfx, zero_apply, sub_zero, smul_eq_mul]
      using (TauCeti.isLittleO_sub_taylor_two_of_hasFDerivAt
        (hf.mono fun z hz ↦ hz.hasFDerivAt) hD.hasFDerivAt).comp_tendsto hxd
  -- Scaled by `c n ^ 2`, the remainder tends to `0`, since `‖c n • d n‖` is bounded.
  have hR' : Tendsto (fun n ↦ (c n : ℝ) ^ 2 * (f (x + d n) - f x - 2⁻¹ * H (d n) (d n))) l
      (𝓝 0) := by
    have h₁ := ((isBigO_refl (fun n ↦ (c n : ℝ) ^ 2) l).mul_isLittleO hR).congr_right
      (g₂ := fun n ↦ ‖(c n : ℝ) • d n‖ ^ 2) fun n ↦ by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact (isLittleO_one_iff ℝ).1 (h₁.trans_isBigO ((hcd'.norm.pow 2).isBigO_one ℝ))
  have hlim := (((H.continuous₂.tendsto (y, y)).comp (hcd'.prodMk_nhds hcd')).const_mul
    (2⁻¹ : ℝ)).add hR'
  have hev : ∀ᶠ n in l, 0 ≤ 2⁻¹ * H ((c n : ℝ) • d n) ((c n : ℝ) • d n) +
      (c n : ℝ) ^ 2 * (f (x + d n) - f x - 2⁻¹ * H (d n) (d n)) := by
    filter_upwards [(tendsto_nhdsWithin_iff.2 ⟨hxd, hds⟩).eventually hmin] with n hn
    have hsplit : 2⁻¹ * H ((c n : ℝ) • d n) ((c n : ℝ) • d n) +
        (c n : ℝ) ^ 2 * (f (x + d n) - f x - 2⁻¹ * H (d n) (d n)) =
        (c n : ℝ) ^ 2 * (f (x + d n) - f x) := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    rw [hsplit]
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.2 hn)
  have hge := ge_of_tendsto hlim hev
  rw [Function.uncurry_apply_pair, add_zero] at hge
  linarith
