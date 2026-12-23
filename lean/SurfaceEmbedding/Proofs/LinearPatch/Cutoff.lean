-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# A cutoff of logarithmic type

The function `ψ (1 - c log (|x|² / r²))`, with a smooth step `ψ`, is one on the ball of radius `r` and zero
off a larger ball. The product of `|x|` and its derivative is of size `c`.
-/

namespace SurfaceEmbedding.LinearPatch

open Set Topology Filter
open scoped ContDiff

/-- The derivative of the smooth step is bounded. -/
lemma exists_bound_deriv_step : ∃ C, 0 ≤ C ∧ ∀ t, |deriv Real.smoothTransition t| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  refine ⟨C, hC0, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact hC t ht
  have h1 : deriv Real.smoothTransition t = 0 := by
    rcases not_and_or.1 ht with h | h
    · have h2 : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds (not_le.1 h)] with s hs
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [h2.deriv_eq, deriv_const]
    · have h2 : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds (not_le.1 h)] with s hs
        exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [h2.deriv_eq, deriv_const]
  rw [h1, abs_zero]
  exact hC0

/-- The logarithmic cutoff. -/
noncomputable def logCut (c r : ℝ) (x : E 2) : ℝ :=
  Real.smoothTransition (1 - c * Real.log (‖x‖ ^ 2 / r ^ 2))

variable {c r : ℝ}

lemma logCut_nonneg (x : E 2) : 0 ≤ logCut c r x := Real.smoothTransition.nonneg _

lemma logCut_le_one (x : E 2) : logCut c r x ≤ 1 := Real.smoothTransition.le_one _

lemma logCut_eq_one (hc : 0 < c) (hr : 0 < r) {x : E 2} (hx : ‖x‖ ≤ r) : logCut c r x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have h1 : ‖x‖ ^ 2 / r ^ 2 ≤ 1 :=
    (div_le_one (by positivity)).2 (pow_le_pow_left₀ (norm_nonneg x) hx 2)
  have h2 := Real.log_nonpos (by positivity) h1
  nlinarith

lemma logCut_eq_zero (hc : 0 < c) (hr : 0 < r) {x : E 2}
    (hx : r * Real.exp (1 / (2 * c)) ≤ ‖x‖) : logCut c r x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : Real.exp (1 / c) ≤ ‖x‖ ^ 2 / r ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (1 / c) * r ^ 2 = (r * Real.exp (1 / (2 * c))) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_comm]
          congr 2
          push_cast
          field_simp
      _ ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at h2
  have h3 : c * (1 / c) ≤ c * Real.log (‖x‖ ^ 2 / r ^ 2) := mul_le_mul_of_nonneg_left h2 hc.le
  rw [mul_one_div_cancel hc.ne'] at h3
  linarith

lemma ratio_ne_zero (hr : 0 < r) {x : E 2} (hx : x ≠ 0) : ‖x‖ ^ 2 / r ^ 2 ≠ 0 := by
  have := norm_pos_iff.2 hx
  positivity

lemma contDiff_logCut (hc : 0 < c) (hr : 0 < r) : ContDiff ℝ ∞ (logCut c r) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : E 2) hr] with y hy
    exact logCut_eq_one hc hr (mem_ball_zero_iff.1 hy).le
  · refine Real.smoothTransition.contDiffAt.comp x (contDiffAt_const.sub (contDiffAt_const.mul ?_))
    exact ((contDiff_norm_sq ℝ).contDiffAt.div_const _).log (ratio_ne_zero hr hx)

/-- The derivative of the cutoff off the centre. -/
lemma fderiv_logCut (hr : 0 < r) {x : E 2} (hx : x ≠ 0) (v : E 2) :
    fderiv ℝ (logCut c r) x v =
      deriv Real.smoothTransition (1 - c * Real.log (‖x‖ ^ 2 / r ^ 2)) *
        (-(c * (2 * inner ℝ x v / ‖x‖ ^ 2))) := by
  have hn := (norm_pos_iff.2 hx).ne'
  have h1 : HasFDerivAt (fun x : E 2 => ‖x‖ ^ 2 / r ^ 2)
      ((r ^ 2)⁻¹ • (2 • innerSL ℝ x : E 2 →L[ℝ] ℝ)) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul ((r ^ 2)⁻¹)
    simpa only [div_eq_inv_mul] using h
  have h2 := ((h1.log (ratio_ne_zero hr hx)).const_mul c).const_sub 1
  have h3 : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (1 - c * Real.log (‖x‖ ^ 2 / r ^ 2)))
      (1 - c * Real.log (‖x‖ ^ 2 / r ^ 2)) :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) _).hasDerivAt
  have h4 := h3.comp_hasFDerivAt x h2
  have h5 : fderiv ℝ (logCut c r) x = _ := h4.fderiv
  rw [h5]
  simp only [smul_apply, neg_apply, smul_eq_mul, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

/-- A smooth cutoff that is one near the centre and vanishes off a given ball, such that the product of `|x|`
and the derivative is as small as we like. -/
theorem exists_cutoff {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) : ∃ (χ : E 2 → ℝ) (r : ℝ), 0 < r ∧ r < ρ ∧
    ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧ (∀ x, ‖x‖ ≤ r → χ x = 1) ∧
      (∀ x, ρ ≤ ‖x‖ → χ x = 0) ∧ ∀ x v, ‖x‖ * |fderiv ℝ χ x v| ≤ κ * ‖v‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_step
  let c := κ / (2 * (C + 1))
  have hc : 0 < c := by positivity
  have hcC : 2 * c * C ≤ κ := by
    have h1 : c * (2 * (C + 1)) = κ := div_mul_cancel₀ _ (by positivity)
    nlinarith
  let r := ρ * Real.exp (-(1 / (2 * c)))
  have hr : 0 < r := by positivity
  have hrρ : r * Real.exp (1 / (2 * c)) = ρ := by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  refine ⟨logCut c r, r, hr, ?_, contDiff_logCut hc hr, logCut_nonneg, logCut_le_one,
    fun x hx => logCut_eq_one hc hr hx, fun x hx => logCut_eq_zero hc hr (hrρ.le.trans hx),
    fun x v => ?_⟩
  · have h1 : Real.exp (-(1 / (2 * c))) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))
    exact mul_lt_of_lt_one_right hρ h1
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [norm_zero, zero_mul]
      positivity
    have hn := norm_pos_iff.2 hx
    rw [fderiv_logCut hr hx, abs_mul, abs_neg, abs_mul, abs_of_pos hc, abs_div, abs_mul,
      abs_of_pos (two_pos (α := ℝ)), abs_of_pos (pow_pos hn 2)]
    have h1 : 2 * |inner ℝ x v| / ‖x‖ ^ 2 ≤ 2 * ‖v‖ / ‖x‖ := by
      rw [div_le_div_iff₀ (by positivity) hn]
      nlinarith [mul_le_mul_of_nonneg_right (abs_real_inner_le_norm x v) hn.le]
    calc ‖x‖ * (|deriv Real.smoothTransition (1 - c * Real.log (‖x‖ ^ 2 / r ^ 2))| *
          (c * (2 * |inner ℝ x v| / ‖x‖ ^ 2)))
        ≤ ‖x‖ * (C * (c * (2 * ‖v‖ / ‖x‖))) := by
          gcongr
          exact hC _
      _ = 2 * c * C * ‖v‖ := by field_simp
      _ ≤ κ * ‖v‖ := by gcongr

end SurfaceEmbedding.LinearPatch
