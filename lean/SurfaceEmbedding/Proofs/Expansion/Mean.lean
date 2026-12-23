-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import SurfaceEmbedding.Proofs.Expansion.Param

@[expose] public section

/-!
# The mean and the primitive of a function of the phase

For a continuous function `u` with period `2π` the function `∫₀ᶿ u - θ mean(u)` is periodic, and its derivative
is `u - mean(u)`.
-/

namespace SurfaceEmbedding.Expansion

open Set Topology Filter MeasureTheory
open scoped ContDiff

section Mean

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The mean over the interval `[0, 2π]`. -/
noncomputable def mean (u : ℝ → X) : X := (2 * Real.pi)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), u t

/-- The primitive of `u - mean(u)` that vanishes at zero. -/
noncomputable def prim (u : ℝ → X) (θ : ℝ) : X := (∫ t in (0 : ℝ)..θ, u t) - θ • mean u

theorem two_pi_ne : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'

variable {u v : ℝ → X}

theorem mean_add (hu : Continuous u) (hv : Continuous v) :
    mean (fun t => u t + v t) = mean u + mean v := by
  rw [mean, intervalIntegral.integral_add (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _),
    smul_add]
  rfl

theorem mean_smul (r : ℝ) (u : ℝ → X) : mean (fun t => r • u t) = r • mean u := by
  rw [mean, intervalIntegral.integral_smul, smul_comm]
  rfl

theorem mean_const [CompleteSpace X] (x : X) : mean (fun _ => x) = x := by
  rw [mean, intervalIntegral.integral_const, sub_zero, smul_smul, inv_mul_cancel₀ two_pi_ne, one_smul]

theorem mean_zero : mean (fun _ => (0 : X)) = 0 := by simp [mean]

theorem mean_clm [CompleteSpace X] [CompleteSpace Y] (L : X →L[ℝ] Y) (hu : Continuous u) :
    mean (fun t => L (u t)) = L (mean u) := by
  rw [mean, L.intervalIntegral_comp_comm (hu.intervalIntegrable _ _), mean, map_smul]

theorem mean_sub_const [CompleteSpace X] (hu : Continuous u) (x : X) :
    mean (fun t => u t - x) = mean u - x := by
  simp only [sub_eq_add_neg]
  rw [mean_add hu continuous_const, mean_const]

theorem prim_add (hu : Continuous u) (hv : Continuous v) (θ : ℝ) :
    prim (fun t => u t + v t) θ = prim u θ + prim v θ := by
  rw [prim, intervalIntegral.integral_add (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _),
    mean_add hu hv, prim, prim, smul_add]
  abel

theorem prim_smul (r : ℝ) (u : ℝ → X) (θ : ℝ) : prim (fun t => r • u t) θ = r • prim u θ := by
  rw [prim, intervalIntegral.integral_smul, mean_smul, prim, smul_sub, smul_comm θ r]

theorem prim_zero (θ : ℝ) : prim (fun _ => (0 : X)) θ = 0 := by simp [prim, mean_zero]

theorem prim_clm [CompleteSpace X] [CompleteSpace Y] (L : X →L[ℝ] Y) (hu : Continuous u) (θ : ℝ) :
    prim (fun t => L (u t)) θ = L (prim u θ) := by
  rw [prim, L.intervalIntegral_comp_comm (hu.intervalIntegrable _ _), mean_clm L hu, prim, map_sub,
    map_smul]

theorem hasDerivAt_prim [CompleteSpace X] (hu : Continuous u) (θ : ℝ) :
    HasDerivAt (prim u) (u θ - mean u) θ := by
  have h1 := intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 θ)
    (hu.stronglyMeasurableAtFilter _ _) hu.continuousAt
  have h2 := (hasDerivAt_id θ).smul_const (mean u)
  rw [one_smul] at h2
  exact h1.sub h2

theorem prim_periodic (hu : Continuous u) (hp : Function.Periodic u (2 * Real.pi)) :
    Function.Periodic (prim u) (2 * Real.pi) := by
  intro θ
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hu.intervalIntegrable (μ := volume) 0 θ)
    (hu.intervalIntegrable θ (θ + 2 * Real.pi))
  have h2 := hp.intervalIntegral_add_eq θ 0
  rw [zero_add] at h2
  have h3 : (∫ t in (0 : ℝ)..(2 * Real.pi), u t) = (2 * Real.pi) • mean u := by
    rw [mean, smul_smul, mul_inv_cancel₀ two_pi_ne, one_smul]
  rw [prim, ← h1, h2, h3, prim, add_smul]
  abel

end Mean

end SurfaceEmbedding.Expansion
