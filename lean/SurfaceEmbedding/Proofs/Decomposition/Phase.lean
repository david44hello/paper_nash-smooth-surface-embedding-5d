-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Decomposition.Hessian

@[expose] public section

/-!
# Quadratic phases in the plane and their coordinates

The phase `(α + a)·w + L |w|² / 2` with `w = x - c`, completed by the linear function `α₀ w₁ - α₁ w₀`, gives
coordinates on every ball around `c` on which `|a| + L |w| < |α|`.
-/

namespace SurfaceEmbedding.Decomposition

open Set Topology Filter Metric
open scoped ContDiff

/-- The differential of the phase with linear part `β` at `x`. -/
noncomputable def phaseC (β : E 2) (L : ℝ) (c x : E 2) : Cov := fun i => β i + L * (x i - c i)

/-- The phase and the complementary linear function. -/
noncomputable def phaseMap (α a : E 2) (L : ℝ) (c x : E 2) : E 2 :=
  !₂[(α + a) 0 * (x 0 - c 0) + (α + a) 1 * (x 1 - c 1) +
      L / 2 * ((x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2), α 0 * (x 1 - c 1) - α 1 * (x 0 - c 0)]

variable {α a c x : E 2} {L ρ : ℝ}

lemma contDiff_phaseMap : ContDiff ℝ ∞ (phaseMap α a L c) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [phaseMap] <;> fun_prop

lemma hasFDerivAt_coord (i : Fin 2) :
    HasFDerivAt (fun x : E 2 => x i - c i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.sub_const _

lemma fderiv_phaseMap (v : E 2) : fderiv ℝ (phaseMap α a L c) x v =
    !₂[phaseC (α + a) L c x 0 * v 0 + phaseC (α + a) L c x 1 * v 1, α 0 * v 1 - α 1 * v 0] := by
  have h : HasFDerivAt (phaseMap α a L c) (fderiv ℝ (phaseMap α a L c) x) x :=
    ((contDiff_phaseMap.differentiable (by simp)) x).hasFDerivAt
  have hp := fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x h
  have h0 := hasFDerivAt_coord (c := c) (x := x) 0
  have h1 := hasFDerivAt_coord (c := c) (x := x) 1
  have k0 := (((h0.const_mul ((α + a) 0)).add (h1.const_mul ((α + a) 1))).add
    (((h0.pow 2).add (h1.pow 2)).const_mul (L / 2)))
  have k1 := (h1.const_mul (α 0)).sub (h0.const_mul (α 1))
  have e0 := congrArg (fun T => T v) ((hp 0).unique (k0.congr_of_eventuallyEq
    (Eventually.of_forall fun y => by simp [phaseMap])))
  have e1 := congrArg (fun T => T v) ((hp 1).unique (k1.congr_of_eventuallyEq
    (Eventually.of_forall fun y => by simp [phaseMap])))
  ext i
  fin_cases i
  · refine e0.trans ?_
    simp [phaseC]
    ring
  · refine e1.trans ?_
    simp

lemma phaseC_dot_pos (h : ‖a‖ + L * ρ < ‖α‖) (hL : 0 ≤ L) (hx : x ∈ closedBall c ρ) :
    0 < phaseC (α + a) L c x 0 * α 0 + phaseC (α + a) L c x 1 * α 1 := by
  have h1 : phaseC (α + a) L c x 0 * α 0 + phaseC (α + a) L c x 1 * α 1 =
      ‖α‖ ^ 2 + inner ℝ (a + L • (x - c)) α := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [phaseC, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  have h2 := abs_real_inner_le_norm (a + L • (x - c)) α
  have h3 : ‖a + L • (x - c)‖ ≤ ‖a‖ + L * ρ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hL]
    have : ‖x - c‖ ≤ ρ := by simpa [dist_eq_norm] using hx
    gcongr
  have h4 : 0 < ‖α‖ := by
    have : 0 ≤ ‖a + L • (x - c)‖ := norm_nonneg _
    linarith
  have h5 := neg_le_of_abs_le h2
  have h6 : ‖a + L • (x - c)‖ * ‖α‖ < ‖α‖ * ‖α‖ := mul_lt_mul_of_pos_right (h3.trans_lt h) h4
  rw [h1]
  nlinarith

lemma eq_zero_of_dot {p : Cov} {v : E 2} (hp : 0 < p 0 * α 0 + p 1 * α 1)
    (h0 : p 0 * v 0 + p 1 * v 1 = 0) (h1 : α 0 * v 1 - α 1 * v 0 = 0) : v = 0 := by
  have h2 : (p 0 * α 0 + p 1 * α 1) * v 0 = 0 := by linear_combination α 0 * h0 - p 1 * h1
  have h3 : (p 0 * α 0 + p 1 * α 1) * v 1 = 0 := by linear_combination α 1 * h0 + p 0 * h1
  ext i
  fin_cases i
  · exact (mul_eq_zero.1 h2).resolve_left hp.ne'
  · exact (mul_eq_zero.1 h3).resolve_left hp.ne'

lemma injective_fderiv_phaseMap (h : ‖a‖ + L * ρ < ‖α‖) (hL : 0 ≤ L) (hx : x ∈ closedBall c ρ) :
    Function.Injective (fderiv ℝ (phaseMap α a L c) x) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [fderiv_phaseMap] at hv
  have h0 := congrArg (fun w : E 2 => w 0) hv
  have h1 := congrArg (fun w : E 2 => w 1) hv
  simp at h0 h1
  exact eq_zero_of_dot (phaseC_dot_pos h hL hx) h0 h1

lemma injOn_phaseMap (h : ‖a‖ + L * ρ < ‖α‖) (hL : 0 ≤ L) :
    InjOn (phaseMap α a L c) (closedBall c ρ) := by
  intro x hx y hy hxy
  have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ closedBall c ρ :=
    convex_closedBall c ρ hx hy (by norm_num) (by norm_num) (by norm_num)
  have h0 := congrArg (fun w : E 2 => w 0) hxy
  have h1 := congrArg (fun w : E 2 => w 1) hxy
  simp [phaseMap] at h0 h1
  have h2 : x - y = 0 := by
    refine eq_zero_of_dot (phaseC_dot_pos h hL hm) ?_ ?_
    · simp [phaseC]
      linear_combination h0
    · simp
      linear_combination h1
  exact sub_eq_zero.1 h2

/-- The derivative of the coordinates as a linear equivalence. -/
noncomputable def phaseEquiv (h : ‖a‖ + L * ρ < ‖α‖) (hL : 0 ≤ L) (hx : x ∈ closedBall c ρ) :
    E 2 ≃L[ℝ] E 2 :=
  (LinearEquiv.ofInjectiveEndo (fderiv ℝ (phaseMap α a L c) x).toLinearMap
    (injective_fderiv_phaseMap h hL hx)).toContinuousLinearEquiv

lemma phaseEquiv_coe (h : ‖a‖ + L * ρ < ‖α‖) (hL : 0 ≤ L) (hx : x ∈ closedBall c ρ) :
    (phaseEquiv h hL hx : E 2 →L[ℝ] E 2) = fderiv ℝ (phaseMap α a L c) x := by
  ext v
  rfl

/-- The coordinates on a ball. -/
noncomputable def phaseHom (c : E 2) (h : ‖a‖ + L * ρ < ‖α‖) (hL : 0 ≤ L) :
    OpenPartialHomeomorph (E 2) (E 2) :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    (InjOn.toPartialEquiv (phaseMap α a L c) (ball c ρ)
      ((injOn_phaseMap h hL).mono ball_subset_closedBall))
    contDiff_phaseMap.continuous.continuousOn
    (by
      refine isOpenMap_iff_nhds_le.2 fun x => ?_
      have hx : (x : E 2) ∈ closedBall c ρ := ball_subset_closedBall x.2
      have h1 : HasStrictFDerivAt (phaseMap α a L c) (phaseEquiv h hL hx : E 2 →L[ℝ] E 2) x := by
        rw [phaseEquiv_coe]
        exact contDiff_phaseMap.contDiffAt.hasStrictFDerivAt (by simp)
      have h2 := h1.map_nhds_eq_of_equiv
      have h3 := (isOpen_ball (x := c) (ε := ρ)).isOpenEmbedding_subtypeVal.map_nhds_eq x
      refine (h2.symm.trans ((congrArg (map (phaseMap α a L c)) h3).symm.trans ?_)).le
      exact Filter.map_map)
    isOpen_ball

lemma phaseHom_coe (h : ‖a‖ + L * ρ < ‖α‖) (hL : 0 ≤ L) :
    ⇑(phaseHom c h hL) = phaseMap α a L c := rfl

lemma phaseHom_source (h : ‖a‖ + L * ρ < ‖α‖) (hL : 0 ≤ L) :
    (phaseHom c h hL).source = ball c ρ := rfl

lemma contDiffAt_phaseHom_symm (h : ‖a‖ + L * ρ < ‖α‖) (hL : 0 ≤ L) {y : E 2}
    (hy : y ∈ (phaseHom c h hL).target) : ContDiffAt ℝ ∞ (phaseHom c h hL).symm y := by
  have hx : (phaseHom c h hL).symm y ∈ closedBall c ρ :=
    ball_subset_closedBall ((phaseHom c h hL).map_target hy)
  refine (phaseHom c h hL).contDiffAt_symm (f₀' := phaseEquiv h hL hx) hy ?_
    contDiff_phaseMap.contDiffAt
  rw [phaseEquiv_coe, phaseHom_coe]
  exact ((contDiff_phaseMap.differentiable (by simp)) _).hasFDerivAt

end SurfaceEmbedding.Decomposition
