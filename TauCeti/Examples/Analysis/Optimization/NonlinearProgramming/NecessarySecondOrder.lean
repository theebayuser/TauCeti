/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Optimization.NonlinearProgramming.NecessarySecondOrder

/-!
# An example of the second-order necessary condition

On the half-line `{y : ℝ | -y ≤ 0}`, the objective `-y ^ 2` has no local minimum at `0`. The
first-order conditions do not detect this: LICQ holds at `0`, the derivative of `-y ^ 2` vanishes
there, and `μ = 0` is a Karush-Kuhn-Tucker multiplier. But `1` is a critical direction, and the
Hessian of the Lagrangian at `1` is `-2`, so
`TauCeti.NonlinearProgramming.lagrangianHessian_nonneg_of_licq` excludes a local minimum. The
direction `1` does not keep the active constraint at equality, so a second-order test only on the
subspace where all active constraints are held at equality does not detect this.
-/

open TauCeti.NonlinearProgramming

/-- On the half-line `{y : ℝ | -y ≤ 0}`, the objective `-y ^ 2` has no local minimum at `0`,
because the Hessian of the Lagrangian of the multiplier `μ = 0` is negative at the critical
direction `1`. -/
example : ¬IsLocalMinOn (fun y : ℝ ↦ -y ^ 2)
    (feasibleSet (fun _ : Unit ↦ fun y : ℝ ↦ -y) (Empty.elim : Empty → ℝ → ℝ)) 0 := by
  intro hmin
  have hg (d : ℝ) : fderiv ℝ (fun y : ℝ ↦ -y) 0 d = -d := by
    rw [(hasDerivAt_neg (0 : ℝ)).hasFDerivAt.fderiv]
    simp
  have hf : fderiv ℝ (fun y : ℝ ↦ -y ^ 2) 0 = 0 := by
    rw [(hasDerivAt_pow 2 (0 : ℝ)).fun_neg.hasFDerivAt.fderiv]
    ext
    simp
  have hlicq : LICQ (fun _ : Unit ↦ fun y : ℝ ↦ -y) (Empty.elim : Empty → ℝ → ℝ) 0 :=
    licq_iff.2 <| ((linearIndependent_subsingleton_index_iff _).2 fun _ h0 ↦ by
      simpa [hg] using congrArg (fun φ : StrongDual ℝ ℝ ↦ φ 1) h0).sum_type
      linearIndependent_empty_type (by simp [Set.range_eq_empty])
  have hkkt : IsKKTMultiplier (fun y : ℝ ↦ -y ^ 2) (fun _ : Unit ↦ fun y : ℝ ↦ -y)
      (Empty.elim : Empty → ℝ → ℝ) 0 0 Empty.elim :=
    ⟨fun _ ↦ le_rfl, fun _ ↦ zero_mul _, by simp [hf]⟩
  have hd : (1 : ℝ) ∈ criticalCone (fun y : ℝ ↦ -y ^ 2) (fun _ : Unit ↦ fun y : ℝ ↦ -y)
      (Empty.elim : Empty → ℝ → ℝ) 0 := by
    simp [mem_criticalCone, mem_linearizedCone, hf, hg]
  have hneg : ContDiff ℝ 1 fun y : ℝ ↦ -y := by fun_prop
  have h := lagrangianHessian_nonneg_of_licq (by simp [mem_feasibleSet]) hmin (by fun_prop)
    (fun _ _ ↦ by fun_prop) (fun _ _ ↦ hneg.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero)
    (fun j ↦ j.elim) (fun _ h0 ↦ (h0 rfl).elim) (fun j ↦ j.elim) hlicq hkkt hd
  rw [lagrangianHessian_def, TauCeti.fderiv_fderiv_apply_eq_smul_iteratedDeriv,
    iteratedDeriv_fun_neg, iteratedDeriv_pow] at h
  norm_num at h
