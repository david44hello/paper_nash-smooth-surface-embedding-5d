-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# Smoothing by convolution in the plane

A map on a disk whose differences are bounded by an absolutely homogeneous function `N` is a uniform
limit, on a smaller disk, of smooth maps whose derivatives are bounded by `N`.
-/

namespace SurfaceEmbedding.ShortSmoothing

open Set Metric MeasureTheory Filter Topology
open scoped ContDiff Convolution

section Derivative

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A derivative is bounded by every absolutely homogeneous function that bounds the differences. -/
theorem norm_fderiv_le_of_diff {h : V → W} {x : V} {s : Set V} (hs : s ∈ 𝓝 x)
    (hd : DifferentiableAt ℝ h x) {N : V → ℝ} (hN0 : ∀ v, 0 ≤ N v)
    (hN : ∀ (t : ℝ) (v : V), N (t • v) = |t| * N v) (hb : ∀ y ∈ s, ‖h y - h x‖ ≤ N (y - x))
    (v : V) : ‖fderiv ℝ h x v‖ ≤ N v := by
  have h2 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h3 : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • v) := by simpa using hd.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => h (x + t • v)) (fderiv ℝ h x v) 0 :=
    h3.comp_hasDerivAt (0 : ℝ) h2
  have h4 : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    have h5 : Continuous fun t : ℝ => x + t • v := by fun_prop
    simpa using h5.tendsto 0
  refine h1.le_of_lip' (hN0 v) ?_
  filter_upwards [h4 hs] with t ht
  have h5 := hb _ ht
  rw [add_sub_cancel_left, hN] at h5
  simpa [mul_comm] using h5

omit [NormedSpace ℝ V] [NormedSpace ℝ W] in
/-- Differences bounded by a continuous function that vanishes at 0 give continuity. -/
theorem continuousOn_of_diff {F : V → W} {s : Set V} {N : V → ℝ} (hNc : Continuous N)
    (hN0 : N 0 = 0) (hb : ∀ x ∈ s, ∀ y ∈ s, ‖F x - F y‖ ≤ N (x - y)) : ContinuousOn F s := by
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun y => N (y - x)) (𝓝[s] x) (𝓝 0) := by
    have h2 : Continuous fun y => N (y - x) := by fun_prop
    have h3 := h2.tendsto x
    rw [sub_self, hN0] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with y hy using hb y hy x hx

end Derivative

variable {m : ℕ}

/-- A convolution with a normed bump function keeps a bound for the differences. -/
theorem norm_convolution_sub_le {G : E 2 → E m} (hG : LocallyIntegrable G volume)
    (φ : ContDiffBump (0 : E 2)) {x y : E 2} {c : ℝ}
    (hb : ∀ t ∈ ball (0 : E 2) φ.rOut, ‖G (y - t) - G (x - t)‖ ≤ c) :
    ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) y -
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) x‖ ≤ c := by
  have hex : ConvolutionExists (φ.normed volume) G (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    φ.hasCompactSupport_normed.convolutionExists_left _ φ.continuous_normed hG
  rw [convolution_def, convolution_def, ← integral_sub (hex y) (hex x)]
  have h1 : ∫ t, φ.normed volume t * c = c := by
    rw [integral_mul_const, φ.integral_normed, one_mul]
  refine (norm_integral_le_of_norm_le (φ.integrable_normed.mul_const c)
    (Eventually.of_forall fun t => ?_)).trans h1.le
  simp only [ContinuousLinearMap.lsmul_apply]
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed t)]
  by_cases ht : t ∈ ball (0 : E 2) φ.rOut
  · exact mul_le_mul_of_nonneg_left (hb t ht) (φ.nonneg_normed t)
  · have h2 : φ.normed volume t = 0 := by
      rw [← Function.notMem_support, φ.support_normed_eq]
      exact ht
    simp [h2]

/-- Smoothing of a map on a disk, with a bound for the derivative. -/
theorem exists_smooth_near {F : E 2 → E m} {x₀ : E 2} {ρ : ℝ} (hρ : 0 < ρ) {N : E 2 → ℝ}
    (hNc : Continuous N) (hN0 : ∀ v, 0 ≤ N v) (hN : ∀ (t : ℝ) (v : E 2), N (t • v) = |t| * N v)
    (hb : ∀ x ∈ closedBall x₀ (2 * ρ), ∀ y ∈ closedBall x₀ (2 * ρ), ‖F x - F y‖ ≤ N (x - y))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : E 2 → E m, ContDiff ℝ ∞ h ∧ (∀ x ∈ ball x₀ ρ, ‖h x - F x‖ ≤ δ) ∧
      ∀ x ∈ ball x₀ ρ, ∀ v, ‖fderiv ℝ h x v‖ ≤ N v := by
  have hz : N 0 = 0 := by simpa using hN 0 0
  have hc : ContinuousOn F (closedBall x₀ (2 * ρ)) := continuousOn_of_diff hNc hz hb
  have hK : IsCompact (closedBall x₀ (2 * ρ)) := isCompact_closedBall _ _
  obtain ⟨r, hr, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hc) δ hδ
  have hs : 0 < min r ρ := lt_min hr hρ
  let φ : ContDiffBump (0 : E 2) := ⟨min r ρ / 2, min r ρ, half_pos hs, half_lt_self hs⟩
  have hφr : φ.rOut ≤ r := min_le_left _ _
  have hφρ : φ.rOut ≤ ρ := min_le_right _ _
  let G : E 2 → E m := (closedBall x₀ (2 * ρ)).indicator F
  have hG : Integrable G volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr (hc.integrableOn_compact hK)
  have hGF : ∀ x ∈ closedBall x₀ (2 * ρ), G x = F x := fun x hx => indicator_of_mem hx F
  have hin : ∀ x ∈ ball x₀ ρ, ∀ t ∈ ball (0 : E 2) φ.rOut, x - t ∈ closedBall x₀ (2 * ρ) := by
    intro x hx t ht
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff] at ht
    rw [mem_closedBall, dist_eq_norm, sub_right_comm]
    linarith [norm_sub_le (x - x₀) t]
  have hsub : ball x₀ ρ ⊆ closedBall x₀ (2 * ρ) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hsm : ContDiff ℝ ∞ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] G) :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hG.locallyIntegrable
  refine ⟨_, hsm, fun x hx => ?_, fun x hx v => ?_⟩
  · rw [← dist_eq_norm, ← hGF x (hsub hx)]
    refine φ.dist_normed_convolution_le hG.aestronglyMeasurable fun y hy => ?_
    have h1 : y ∈ closedBall x₀ (2 * ρ) := by
      rw [mem_ball] at hx hy
      rw [mem_closedBall]
      linarith [dist_triangle y x x₀]
    rw [hGF x (hsub hx), hGF y h1]
    exact (hu y h1 x (hsub hx) ((mem_ball.mp hy).trans_le hφr)).le
  · refine norm_fderiv_le_of_diff (isOpen_ball.mem_nhds hx)
      (hsm.contDiffAt.differentiableAt (by simp)) hN0 hN (fun y hy => ?_) v
    refine norm_convolution_sub_le hG.locallyIntegrable φ fun t ht => ?_
    rw [hGF _ (hin y hy t ht), hGF _ (hin x hx t ht)]
    simpa using hb _ (hin y hy t ht) _ (hin x hx t ht)

end SurfaceEmbedding.ShortSmoothing
