/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Optimization.NonlinearProgramming.ConstraintQualification
public import TauCeti.Analysis.Optimization.NonlinearProgramming.Lagrangian
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Calculus.LocalExtr.SecondOrder
import TauCeti.Analysis.Optimization.NonlinearProgramming.MangasarianFromovitz

/-!
# The second-order necessary condition under linear independence

For a nonlinear program with objective `f`, finitely many inequality constraints `g i ≤ 0` and
equality constraints `h j = 0` on a real Banach space, let `x` be a local minimizer of `f` on the
feasible set at which the linear independence constraint qualification
`TauCeti.NonlinearProgramming.LICQ g h x` holds. This file proves the second-order necessary
condition: for every Karush-Kuhn-Tucker multiplier `(μ, ν)` at `x` and every direction `d` of the
critical cone `TauCeti.NonlinearProgramming.criticalCone f g h x`, the Hessian of the Lagrangian
is nonnegative, `0 ≤ TauCeti.NonlinearProgramming.lagrangianHessian f g h x μ ν d`.

A constraint qualification is needed. On `{y ∈ ℝ² | y₁ ^ 2 ≤ 0}`, the line `{y₁ = 0}`, the
objective `f y = y₂ ^ 2 - y₁ ^ 2` has a local minimum at `0`. The derivatives of `f` and of the
constraint vanish at `0`, so every `μ ≥ 0` is a multiplier and the critical cone is `ℝ²`; for
`μ = 0` the Hessian of the Lagrangian at `d = (1, 0)` is `-2`.

## Main statements

* `TauCeti.NonlinearProgramming.mem_posTangentConeAt_feasibleSet_inter_of_licq`: under LICQ, a
  direction `d` of the linearized cone is tangent to the set of feasible points at which every
  active inequality constraint with `fderiv ℝ (g i) x d = 0` vanishes.
* `TauCeti.NonlinearProgramming.lagrangianHessian_nonneg_of_licq`: the second-order necessary
  condition under LICQ.

## Implementation notes

Let `S` be the set of active indices `i` with `fderiv ℝ (g i) x d = 0`. The program with the
equality constraints `g i` for `i ∈ S` and `h j`, and the inequality constraints `g i` for
`i ∉ S`, satisfies the hypotheses of
`TauCeti.NonlinearProgramming.mem_posTangentConeAt_feasibleSet_of_fderiv_lt` at `d`: LICQ makes
its equality constraints independent, and `d` strictly decreases its active inequality
constraints. So `d` is tangent to its feasible set. On that set the Lagrangian equals `f`,
because a positive multiplier `μ i` forces `i ∈ S` for a critical `d`. So the Lagrangian has a
local minimum there, is stationary at `x`, and the second-order necessary condition on a set
(`IsLocalMinOn.fderiv_fderiv_self_nonneg_of_mem_posTangentConeAt`) applies.

## References

* François Pacaud, Sensitivity analysis for parametric nonlinear programming: a tutorial,
  arXiv:2504.15851, version 1; Theorem 2.4, p. 5.
* Arkadi Nemirovski, *Optimization II: Numerical Methods for Nonlinear Continuous Optimization*,
  lecture notes, Technion, 1999; Theorem 8.2.7, p. 167, with the weaker conclusion on the
  subspace where all active constraints are held at equality.
-/

public section

open Set

namespace TauCeti.NonlinearProgramming

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {g : ι → E → ℝ} {h : κ → E → ℝ} {x d : E}

/-- **Tangent directions under LICQ.** Let `x` be feasible, every inactive inequality constraint
continuous at `x`, every equality constraint strictly differentiable at `x`, and LICQ hold at
`x`. Let `p` select active inequality constraints that are strictly differentiable at `x`. Then
every direction `d` of the linearized cone with `fderiv ℝ (g i) x d = 0` for every `i` with `p i`
is tangent at `x` to the set of feasible points `y` with `g i y = 0` for every `i` with `p i`. -/
theorem mem_posTangentConeAt_feasibleSet_inter_of_licq [Finite ι] [Finite κ] {p : ι → Prop}
    (hx : x ∈ feasibleSet g h) (hgc : ∀ i, g i x ≠ 0 → ContinuousAt (g i) x)
    (hp : ∀ i, p i → g i x = 0) (hg : ∀ i, p i → HasStrictFDerivAt (g i) (fderiv ℝ (g i) x) x)
    (hh : ∀ j, HasStrictFDerivAt (h j) (fderiv ℝ (h j) x) x) (hlicq : LICQ g h x)
    (hd : d ∈ linearizedCone g h x) (hdp : ∀ i, p i → fderiv ℝ (g i) x d = 0) :
    d ∈ posTangentConeAt (feasibleSet g h ∩ {y | ∀ i, p i → g i y = 0}) x := by
  obtain ⟨hxg, hxh⟩ := mem_feasibleSet.1 hx
  obtain ⟨hdg, hdh⟩ := mem_linearizedCone.1 hd
  -- The reduced program: the constraints `g i` with `p i` become equalities. The terms below use
  -- the reductions `g' i = g i`, `h' (Sum.inl i) = g i` and `h' (Sum.inr j) = h j`.
  let g' : {i // ¬p i} → E → ℝ := fun i ↦ g i
  let h' : {i // p i} ⊕ κ → E → ℝ := Sum.elim (fun i ↦ g i) h
  have hsub : feasibleSet g' h' ⊆ feasibleSet g h ∩ {y | ∀ i, p i → g i y = 0} := by
    intro y hy
    obtain ⟨hyg, hyh⟩ := mem_feasibleSet.1 hy
    have hS (i : ι) (hi : p i) : g i y = 0 := hyh (Sum.inl ⟨i, hi⟩)
    refine ⟨mem_feasibleSet.2 ⟨fun i ↦ ?_, fun j ↦ hyh (Sum.inr j)⟩, hS⟩
    by_cases hi : p i
    · exact (hS i hi).le
    · exact hyg ⟨i, hi⟩
  -- The family of LICQ of the reduced program is a subfamily of the family of LICQ.
  have hlicq' : LICQ g' h' x := by
    let e : {i : {i // ¬p i} // g i x = 0} ⊕ ({i // p i} ⊕ κ) → {i // g i x = 0} ⊕ κ :=
      Sum.elim (fun i ↦ Sum.inl ⟨i.val.val, i.property⟩)
        (Sum.map (fun i ↦ ⟨i.val, hp i.val i.property⟩) id)
    have he : Function.Injective e := by
      refine Function.Injective.sumElim
        (fun a b hab ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj (Sum.inl.inj hab))))
        (Sum.map_injective.2 ⟨fun a b hab ↦ Subtype.ext (Subtype.mk.inj hab),
          Function.injective_id⟩) ?_
      rintro a (b | j) hab
      · have hab' : a.val.val = b.val := Subtype.mk.inj (Sum.inl.inj hab)
        exact a.val.property (by rw [hab']; exact b.property)
      · exact Sum.inl_ne_inr hab
    have hfam : Sum.elim (fun i : {i : {i // ¬p i} // g i x = 0} ↦ fderiv ℝ (g' i) x)
        (fun k ↦ fderiv ℝ (h' k) x) =
        Sum.elim (fun i : {i // g i x = 0} ↦ fderiv ℝ (g i) x) (fun j ↦ fderiv ℝ (h j) x) ∘ e := by
      funext k
      rcases k with i | i | j <;> rfl
    rw [licq_iff, hfam]
    exact (licq_iff.1 hlicq).comp e he
  have hx' : x ∈ feasibleSet g' h' :=
    mem_feasibleSet.2 ⟨fun i ↦ hxg i, Sum.forall.2 ⟨fun i ↦ hp i.val i.property, hxh⟩⟩
  have hh' : ∀ k, HasStrictFDerivAt (h' k) (fderiv ℝ (h' k) x) x :=
    Sum.forall.2 ⟨fun i ↦ hg i.val i.property, hh⟩
  have hd' : d ∈ linearizedCone g' h' x :=
    mem_linearizedCone.2 ⟨fun i hi ↦ hdg i hi, Sum.forall.2 ⟨fun i ↦ hdp i.val i.property, hdh⟩⟩
  -- LICQ gives MFCQ for the reduced program, so its tangent cone is its linearized cone.
  have hT : d ∈ posTangentConeAt (feasibleSet g' h') x := by
    rw [posTangentConeAt_feasibleSet_eq_linearizedCone hx' (fun i ↦ hgc i) hh'
      hlicq'.linearIndependent_fderiv (mfcq_iff.1 hlicq'.mfcq).2]
    exact hd'
  exact posTangentConeAt_mono hsub hT

/-- **Second-order necessary condition under LICQ.** Let `x` be a local minimizer of `f` on the
feasible set, with `f` of class `C²` at `x`, every inactive inequality constraint continuous at
`x`, every equality constraint strictly differentiable at `x`, and the constraints with a nonzero
multiplier of class `C²` at `x`. If LICQ holds at `x`, then for every Karush-Kuhn-Tucker
multiplier `(μ, ν)` at `x` and every direction `d` of the critical cone,
`0 ≤ lagrangianHessian f g h x μ ν d`. -/
theorem lagrangianHessian_nonneg_of_licq [Fintype ι] [Fintype κ] {μ : ι → ℝ} {ν : κ → ℝ}
    (hx : x ∈ feasibleSet g h) (hmin : IsLocalMinOn f (feasibleSet g h) x)
    (hf : ContDiffAt ℝ 2 f x) (hgc : ∀ i, g i x ≠ 0 → ContinuousAt (g i) x)
    (hh : ∀ j, HasStrictFDerivAt (h j) (fderiv ℝ (h j) x) x)
    (hg₂ : ∀ i, μ i ≠ 0 → ContDiffAt ℝ 2 (g i) x) (hh₂ : ∀ j, ν j ≠ 0 → ContDiffAt ℝ 2 (h j) x)
    (hlicq : LICQ g h x) (hkkt : IsKKTMultiplier f g h x μ ν)
    (hd : d ∈ criticalCone f g h x) :
    0 ≤ lagrangianHessian f g h x μ ν d := by
  obtain ⟨hdl, hdμ⟩ := hkkt.mem_criticalCone_iff.1 hd
  -- A positive multiplier belongs to an active constraint.
  have hp (i : ι) (hi : 0 < μ i) : g i x = 0 := by
    by_contra hgi
    exact hi.ne' (hkkt.eq_zero_of_ne_zero hgi)
  set t := feasibleSet g h ∩ {y | ∀ i, 0 < μ i → g i y = 0}
  -- On `t` the Lagrangian equals `f`.
  have hLf : ∀ y ∈ t, lagrangian f g h μ ν y = f y := by
    rintro y ⟨hy, hyS⟩
    refine lagrangian_eq_of_forall_mul_eq_zero (fun i ↦ ?_)
      fun j ↦ by rw [(mem_feasibleSet.1 hy).2 j, mul_zero]
    rcases (hkkt.nonneg i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul]
    · rw [hyS i hi, mul_zero]
  have hLx := hLf x ⟨hx, fun i hi ↦ hp i hi⟩
  have hmin' : IsLocalMinOn (lagrangian f g h μ ν) t x := by
    filter_upwards [hmin.mono inter_subset_left, self_mem_nhdsWithin] with y hy hyt
    rw [hLx, hLf y hyt]
    exact hy
  have hL := contDiffAt_lagrangian hf hg₂ hh₂
  rw [← fderiv_fderiv_lagrangian_apply hf hg₂ hh₂]
  exact hmin'.fderiv_fderiv_self_nonneg_of_mem_posTangentConeAt
    ((hL.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt two_ne_zero)
    (hkkt.fderiv_lagrangian_eq_zero (hf.differentiableAt two_ne_zero)
      (fun i hi ↦ (hg₂ i hi).differentiableAt two_ne_zero)
      fun j hj ↦ (hh₂ j hj).differentiableAt two_ne_zero)
    (mem_posTangentConeAt_feasibleSet_inter_of_licq hx hgc hp
      (fun i hi ↦ (hg₂ i hi.ne').hasStrictFDerivAt_fderiv two_ne_zero) hh hlicq hdl hdμ)

end TauCeti.NonlinearProgramming
