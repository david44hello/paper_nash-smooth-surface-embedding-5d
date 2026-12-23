-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CodazziSystem.Lifespan

@[expose] public section

/-!
# A periodic change of variables

Composition with a small smooth periodic function that is the identity near `0` extends local coefficients to
periodic ones, without cutting off their values.
-/

namespace SurfaceEmbedding.CodazziSystem

open Set Topology Filter
open scoped ContDiff

/-- A small smooth function that equals `arcsin y / (2π)` near `0`. -/
theorem exists_smooth_arcsin {η : ℝ} (hη : 0 < η) : ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ y, |h y| ≤ η) ∧
    ∃ ρ > 0, ∀ y, |y| ≤ ρ → h y = Real.arcsin y / (2 * Real.pi) := by
  have h1 : ∀ᶠ y in 𝓝 (0 : ℝ), |Real.arcsin y / (2 * Real.pi)| < η := by
    have hc : Continuous fun y => |Real.arcsin y / (2 * Real.pi)| :=
      (Real.continuous_arcsin.div_const _).abs
    exact hc.continuousAt.eventually_lt continuousAt_const (by simpa using hη)
  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1 h1
  set m : ℝ := min d (1 / 2) with hm
  have hm0 : 0 < m := lt_min hd (by norm_num)
  let B : ContDiffBump (0 : ℝ) := ⟨m / 2, m, by positivity, by linarith⟩
  refine ⟨fun y => B y * (Real.arcsin y / (2 * Real.pi)), ?_, fun y => ?_, m / 2, by positivity, fun y hy => ?_⟩
  · refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : |y| < 1
    · have h2 := abs_lt.1 hy
      exact B.contDiff.contDiffAt.mul ((Real.contDiffAt_arcsin h2.1.ne' h2.2.ne).div_const _)
    · have h2 : ∀ᶠ z in 𝓝 y, B z * (Real.arcsin z / (2 * Real.pi)) = 0 := by
        have h3 : ∀ᶠ z in 𝓝 y, m < |z| :=
          continuousAt_const.eventually_lt continuous_abs.continuousAt
            (lt_of_le_of_lt (min_le_right _ _) (by linarith [not_lt.1 hy]))
        filter_upwards [h3] with z hz
        rw [B.zero_of_le_dist (by simpa [Real.dist_eq] using hz.le), zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h2
  · by_cases hy : |y| < m
    · have h2 := hd' (y := y) (by simpa [Real.dist_eq] using hy.trans_le (min_le_left _ _))
      rw [abs_mul, abs_of_nonneg B.nonneg]
      calc B y * |Real.arcsin y / (2 * Real.pi)| ≤ 1 * |Real.arcsin y / (2 * Real.pi)| := by
            gcongr
            exact B.le_one
        _ ≤ η := by rw [one_mul]; exact h2.le
    · dsimp only
      rw [B.zero_of_le_dist (by simpa [Real.dist_eq] using not_lt.1 hy), zero_mul, abs_zero]
      exact hη.le
  · dsimp only
    rw [B.one_of_mem_closedBall (by simpa [Real.dist_eq] using hy), one_mul]

/-- A small smooth function of period one that is the identity near `0`. -/
theorem exists_periodic_id {η : ℝ} (hη : 0 < η) : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ s, ψ (s + 1) = ψ s) ∧
    (∀ s, |ψ s| ≤ η) ∧ ∃ ρ > 0, ∀ s, |s| < ρ → ψ s = s := by
  obtain ⟨h, hh, hb, ρ, hρ, hρ'⟩ := exists_smooth_arcsin hη
  refine ⟨fun s => h (Real.sin (2 * Real.pi * s)), ?_, fun s => ?_, fun s => hb _,
    min ρ 1 / (2 * Real.pi), by positivity, fun s hs => ?_⟩
  · exact hh.comp (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  · dsimp only
    rw [mul_add, mul_one, Real.sin_add_two_pi]
  · have hpi := Real.pi_gt_three
    rw [lt_div_iff₀ (by positivity)] at hs
    have h1 : |2 * Real.pi * s| < min ρ 1 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      linarith
    have h2 := h1.trans_le (min_le_left _ _)
    have h3 := abs_lt.1 (h1.trans_le (min_le_right _ _))
    dsimp only
    rw [hρ' _ ((Real.abs_sin_le_abs).trans h2.le), Real.arcsin_sin (by linarith) (by linarith)]
    field_simp

/-- The derivative of a smooth periodic function is bounded. -/
theorem exists_deriv_bound {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hper : ∀ s, ψ (s + 1) = ψ s) :
    ∃ M > 0, ∀ s, |deriv ψ s| ≤ M := by
  have hc : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have hp : Function.Periodic (deriv ψ) 1 := fun s => by
    rw [← deriv_comp_add_const]
    congr 1
    exact funext hper
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 1, by positivity, fun s => ?_⟩
  obtain ⟨y, hy, hy'⟩ := hp.exists_mem_Ico₀ one_pos s
  rw [hy']
  exact (hM y ⟨hy.1, hy.2.le⟩).trans (le_max_left _ _)

end SurfaceEmbedding.CodazziSystem
