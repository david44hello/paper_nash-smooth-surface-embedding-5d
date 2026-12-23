-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.HeightLift.Local

@[expose] public section

/-!
# Arc length on the line

Primitives of smooth positive functions near a point, their inverses, and functions of slope `±1`.
-/

namespace SurfaceEmbedding.HeightLift

open Set Topology Filter
open scoped ContDiff

/-- A smooth function near `0` has a smooth primitive near `0`. -/
theorem exists_primitive {v : ℝ → ℝ} (hv : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ v x) :
    ∃ L : ℝ → ℝ, L 0 = 0 ∧ (∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ L x) ∧ ∀ᶠ x in 𝓝 0, HasDerivAt L (v x) x := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hv
  have h' : ∀ x ∈ Ioo (-δ) δ, ContDiffAt ℝ ∞ v x := fun x hx =>
    h (by rw [Real.dist_eq, sub_zero]; exact abs_lt.mpr hx)
  have hd : ∀ x ∈ Ioo (-δ) δ, HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, v t) (v x) x := by
    intro x hx
    have hc : ContinuousOn v (Ioo (-δ) δ) := fun y hy => (h' y hy).continuousAt.continuousWithinAt
    have hsub : uIcc 0 x ⊆ Ioo (-δ) δ :=
      (convex_Ioo (-δ) δ).ordConnected.uIcc_subset ⟨by linarith, hδ⟩ hx
    refine intervalIntegral.integral_hasDerivAt_right (hc.mono hsub).intervalIntegrable ?_
      (h' x hx).continuousAt
    exact hc.stronglyMeasurableAtFilter isOpen_Ioo x hx
  refine ⟨fun y => ∫ t in (0 : ℝ)..y, v t, by simp, ?_, ?_⟩
  · have hon : ContDiffOn ℝ ∞ (fun y => ∫ t in (0 : ℝ)..y, v t) (Ioo (-δ) δ) := by
      rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt, ?_⟩
      exact ContDiffOn.congr (fun x hx => (h' x hx).contDiffWithinAt) fun x hx => (hd x hx).deriv
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with x hx
    exact hon.contDiffAt (isOpen_Ioo.mem_nhds hx)
  · filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ] with x hx using hd x hx

/-- A function of slope `±1` that vanishes at `0` is `x` or `-x` near `0`. -/
theorem eq_or_neg_of_abs_deriv {l : ℝ → ℝ} (hl : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ l x) (h0 : l 0 = 0)
    (hd : ∀ᶠ x in 𝓝 0, |deriv l x| = 1) : (∀ᶠ x in 𝓝 0, l x = x) ∨ ∀ᶠ x in 𝓝 0, l x = -x := by
  have hc : ContinuousAt (deriv l) 0 :=
    ((hl.self_of_nhds.fderiv_right (m := ∞) (by simp)).continuousAt).clm_apply continuousAt_const
  have key : ∀ s : ℝ, (∀ᶠ x in 𝓝 0, deriv l x = s) → ∀ᶠ x in 𝓝 0, l x = s * x := by
    intro s hs
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (hl.and hs)
    have h' : ∀ x ∈ Ioo (-δ) δ, HasDerivAt (fun y => l y - s * y) 0 x := by
      intro x hx
      obtain ⟨h1, h2⟩ := h (show dist x 0 < δ by rw [Real.dist_eq, sub_zero]; exact abs_lt.mpr hx)
      have h3 := (h1.differentiableAt (by simp)).hasDerivAt
      rw [h2] at h3
      have h4 := h3.sub ((hasDerivAt_id x).const_mul s)
      simp only [mul_one, sub_self] at h4
      exact h4
    have h0m : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
    filter_upwards [Ioo_mem_nhds h0m.1 h0m.2] with x hx
    have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (f := fun y => l y - s * y) (fun y hy => (h' y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (h' y hy).deriv) hx h0m
    simp only [h0, mul_zero, sub_zero] at this
    linarith
  have h1 := hd.self_of_nhds
  rcases (abs_eq one_pos.le).mp h1 with h2 | h2
  · left
    have h3 : ∀ᶠ x in 𝓝 0, 0 < deriv l x := hc.eventually_mem (Ioi_mem_nhds (by rw [h2]; exact one_pos))
    have h4 := key 1 (by
      filter_upwards [h3, hd] with x a b
      rwa [abs_of_pos a] at b)
    simpa using h4
  · right
    have h3 : ∀ᶠ x in 𝓝 0, deriv l x < 0 :=
      hc.eventually_mem (Iio_mem_nhds (by rw [h2]; norm_num))
    have h4 := key (-1) (by
      filter_upwards [h3, hd] with x a b
      rw [abs_of_neg a] at b
      linarith)
    simpa using h4

end SurfaceEmbedding.HeightLift
