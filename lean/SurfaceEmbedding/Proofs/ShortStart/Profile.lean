-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# A smooth decreasing function that is small together with its derivative

The function is the tail integral of a small smooth positive function.
-/

namespace SurfaceEmbedding.ShortStart

open Set Topology Manifold Filter MeasureTheory
open scoped Manifold ContDiff

/-- There is a smooth positive function below a positive nonincreasing function. -/
theorem exists_smooth_lt {δ : ℝ → ℝ} (hδ : Antitone δ) (h0 : ∀ t, 0 < δ t) :
    ∃ m : ℝ → ℝ, ContDiff ℝ ∞ m ∧ ∀ t, m t ∈ Ioo 0 (δ t) := by
  have hloc : ∀ x : ℝ, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, c ∈ Ioo 0 (δ y) := fun x => by
    refine ⟨δ (x + 1) / 2, ?_⟩
    filter_upwards [Iio_mem_nhds (lt_add_one x)] with y hy
    have h1 := hδ (le_of_lt hy)
    have h2 := h0 (x + 1)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨m, hm⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞))
    𝓘(ℝ, ℝ) (t := fun x : ℝ => Ioo 0 (δ x)) (fun x => convex_Ioo _ _) hloc
  exact ⟨m, m.contMDiff.contDiff, hm⟩

/-- The tail integral of a function. -/
noncomputable def tail (m : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in Ioi t, m s

theorem hasDerivAt_tail {m : ℝ → ℝ} (hc : Continuous m) (hi : ∀ t, IntegrableOn m (Ioi t))
    (t : ℝ) : HasDerivAt (tail m) (-m t) t := by
  have h1 : tail m = fun s => tail m 0 - ∫ u in (0 : ℝ)..s, m u := by
    funext s
    have h2 := intervalIntegral.integral_interval_add_Ioi (hi 0) (hi s)
    simp only [tail]
    linarith
  rw [h1]
  exact (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_sub (tail m 0)

theorem contDiff_tail {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) (hi : ∀ t, IntegrableOn m (Ioi t)) :
    ContDiff ℝ ∞ (tail m) := by
  have h1 := hasDerivAt_tail hm.continuous hi
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (h1 t).differentiableAt, ?_⟩
  have h2 : deriv (tail m) = fun t => -m t := funext fun t => (h1 t).deriv
  rw [h2]
  exact hm.neg

/-- For a positive nonincreasing function `c` there is a smooth positive function with negative
derivative such that both are bounded by `c(t) exp(-t)`. -/
theorem exists_profile {c : ℝ → ℝ} (hc : Antitone c) (h0 : ∀ t, 0 < c t) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ t, 0 < b t) ∧ (∀ t, deriv b t < 0) ∧
      ∀ t, b t ≤ c t * Real.exp (-t) ∧ |deriv b t| ≤ c t * Real.exp (-t) := by
  have hanti : Antitone fun t => c t * Real.exp (-t) := fun s t hst =>
    mul_le_mul (hc hst) (Real.exp_le_exp.mpr (neg_le_neg hst)) (Real.exp_pos _).le (h0 s).le
  obtain ⟨m, hm, hmb⟩ := exists_smooth_lt hanti fun t => mul_pos (h0 t) (Real.exp_pos _)
  have hle : ∀ t, ∀ s ∈ Ioi t, m s ≤ c t * Real.exp (-s) := fun t s hs =>
    (hmb s).2.le.trans (mul_le_mul_of_nonneg_right (hc (le_of_lt hs)) (Real.exp_pos _).le)
  have hexp : ∀ t, IntegrableOn (fun s => c t * Real.exp (-s)) (Ioi t) := fun t =>
    (integrableOn_exp_neg_Ioi t).const_mul (c t)
  have hi : ∀ t, IntegrableOn m (Ioi t) := fun t => by
    refine (hexp t).mono' hm.continuous.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun s hs => ?_)
    rw [Real.norm_of_nonneg (hmb s).1.le]
    exact hle t s hs
  have hd : ∀ t, deriv (tail m) t = -m t := fun t => (hasDerivAt_tail hm.continuous hi t).deriv
  refine ⟨tail m, contDiff_tail hm hi, fun t => ?_, fun t => ?_, fun t => ⟨?_, ?_⟩⟩
  · refine (setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun s => (hmb s).1.le) (hi t)).mpr ?_
    have h1 : Function.support m = univ := eq_univ_of_forall fun s => (hmb s).1.ne'
    rw [h1, univ_inter, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · rw [hd]
    exact neg_neg_of_pos (hmb t).1
  · calc tail m t ≤ ∫ s in Ioi t, c t * Real.exp (-s) :=
          setIntegral_mono_on (hi t) (hexp t) measurableSet_Ioi (hle t)
      _ = c t * Real.exp (-t) := by rw [integral_const_mul, integral_exp_neg_Ioi]
  · rw [hd, abs_neg, abs_of_pos (hmb t).1]
    exact (hmb t).2.le

end SurfaceEmbedding.ShortStart
