-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# A smooth radial contraction of the plane

The map is `x ↦ m(x) x`. The factor `m` is `1` near the centre and `σ` off a small ball. Between them it
falls slowly on the logarithmic scale of the radius, so the radial derivative stays positive.
-/

namespace SurfaceEmbedding.Compression

open Set Topology Filter
open scoped ContDiff

lemma exists_deriv_bound : ∃ K : ℝ, 1 ≤ K ∧ ∀ t, |deriv Real.smoothTransition t| ≤ K := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max K 1, le_max_right _ _, fun t => ?_⟩
  rcases lt_or_ge t 0 with h | h
  · have h1 : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with u hu using Real.smoothTransition.zero_of_nonpos (le_of_lt hu)
    rw [h1.deriv_eq]
    simp
  rcases lt_or_ge 1 t with h' | h'
  · have h1 : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h'] with u hu using Real.smoothTransition.one_of_one_le (le_of_lt hu)
    rw [h1.deriv_eq]
    simp
  · exact (hK t ⟨h, h'⟩).trans (le_max_left _ _)

lemma transition_le {K : ℝ} (hK : ∀ t, |deriv Real.smoothTransition t| ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    Real.smoothTransition t ≤ K * t := by
  have h1 := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := Real.smoothTransition) (C := K) (fun x _ => (Real.smoothTransition.contDiffAt
      (n := 1)).differentiableAt (by simp)) (fun x _ => hK x) (mem_univ 0) (mem_univ t)
  rw [Real.smoothTransition.zero, sub_zero, sub_zero, Real.norm_of_nonneg ht,
    Real.norm_of_nonneg (Real.smoothTransition.nonneg t)] at h1
  exact h1

/-- The factor of the radial map, as a function of the point. -/
noncomputable def factor (σ a L : ℝ) (x : E 2) : ℝ :=
  1 - (1 - σ) * Real.smoothTransition ((Real.log (‖x‖ ^ 2) / 2 - a) / L)

lemma log_sq (x : E 2) : Real.log (‖x‖ ^ 2) / 2 = Real.log ‖x‖ := by
  rw [Real.log_pow]
  push_cast
  ring

lemma factor_le {σ : ℝ} (hσ : σ < 1) (a L : ℝ) (x : E 2) : factor σ a L x ≤ 1 := by
  have := mul_nonneg (sub_nonneg.mpr hσ.le)
    (Real.smoothTransition.nonneg ((Real.log (‖x‖ ^ 2) / 2 - a) / L))
  simp only [factor]
  linarith

lemma le_factor {σ : ℝ} (hσ : σ < 1) (a L : ℝ) (x : E 2) : σ ≤ factor σ a L x := by
  have := mul_le_mul_of_nonneg_left
    (Real.smoothTransition.le_one ((Real.log (‖x‖ ^ 2) / 2 - a) / L)) (sub_nonneg.mpr hσ.le)
  simp only [factor]
  linarith

lemma hasFDerivAt_factor (σ a L : ℝ) {x : E 2} (hx : x ≠ 0) :
    HasFDerivAt (factor σ a L)
      (-((1 - σ) * (deriv Real.smoothTransition ((Real.log (‖x‖ ^ 2) / 2 - a) / L) / L) / ‖x‖ ^ 2) •
        innerSL ℝ x) x := by
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have h1 : HasFDerivAt (fun y : E 2 => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 : HasDerivAt (fun u : ℝ => (Real.log u / 2 - a) / L) ((‖x‖ ^ 2)⁻¹ / 2 / L) (‖x‖ ^ 2) :=
    (((Real.hasDerivAt_log hx2).div_const 2).sub_const a).div_const L
  have h3 : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((Real.log (‖x‖ ^ 2) / 2 - a) / L))
      ((Real.log (‖x‖ ^ 2) / 2 - a) / L) :=
    ((Real.smoothTransition.contDiffAt (n := 1)).differentiableAt (by simp)).hasDerivAt
  have h4 := (((h3.comp (‖x‖ ^ 2) h2).const_mul (1 - σ)).const_sub 1).comp_hasFDerivAt x h1
  refine h4.congr_fderiv ?_
  ext v
  simp only [_root_.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  ring

lemma contDiffAt_factor (σ a L : ℝ) {x : E 2} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (factor σ a L) x := by
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have h1 : ContDiffAt ℝ ∞ (fun y : E 2 => (Real.log (‖y‖ ^ 2) / 2 - a) / L) x :=
    ((((contDiff_norm_sq ℝ).contDiffAt.log hx2).div_const 2).sub contDiffAt_const).div_const L
  exact contDiffAt_const.sub (contDiffAt_const.mul
    ((Real.smoothTransition.contDiff.contDiffAt (x := _)).comp x h1))

/-- The elementary inequality behind the monotonicity of the radius. -/
lemma one_le_mul_factor {σ τ s : ℝ} (hτ : 1 ≤ τ) (hs : s ≤ 1 - σ)
    (hs' : s ≤ σ / 2 * (τ - 1)) : 1 ≤ τ * (1 - s) := by
  rcases le_total (σ * τ) 2 with h | h
  · nlinarith [mul_le_mul_of_nonneg_left hs' (by linarith : 0 ≤ τ),
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hτ)]
  · nlinarith [mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ τ)]

/-- The radial contraction. It is the identity on the ball of radius `b₀` and the multiplication by `σ` off
the ball of radius `b`. Its derivative is `v ↦ m v - c ⟨x, v⟩ x / |x|²` with `σ ≤ m ≤ 1` and
`0 ≤ c ≤ σ / 2`. -/
theorem exists_radial {σ b : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) (hb : 0 < b) :
    ∃ b₀, 0 < b₀ ∧ b₀ < b ∧ ∃ P : E 2 → E 2, ContDiff ℝ ∞ P ∧ (∀ x, ‖x‖ ≤ b₀ → P x = x) ∧
      (∀ x, b ≤ ‖x‖ → P x = σ • x) ∧ (∀ x, b₀ ≤ ‖x‖ → b₀ ≤ ‖P x‖) ∧
      ∀ x, ∃ m c : ℝ, σ ≤ m ∧ m ≤ 1 ∧ 0 ≤ c ∧ c ≤ σ / 2 ∧ P x = m • x ∧
        ∀ v, fderiv ℝ P x v = m • v - (c * (inner ℝ x v / ‖x‖ ^ 2)) • x := by
  obtain ⟨K, hK1, hK⟩ := exists_deriv_bound
  set L : ℝ := 2 * K / σ with hL
  have hLpos : 0 < L := by positivity
  have hKL : K / L = σ / 2 := by
    rw [hL]
    field_simp
  set b₀ : ℝ := b * Real.exp (-L) with hb₀
  have hb₀pos : 0 < b₀ := by positivity
  have hb₀b : b₀ < b := by
    have : Real.exp (-L) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith)
    nlinarith
  have hlog : Real.log b₀ = Real.log b - L := by
    rw [hb₀, Real.log_mul hb.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  set a : ℝ := Real.log b₀ with ha
  set P : E 2 → E 2 := fun x => factor σ a L x • x with hP
  have hin : ∀ x, ‖x‖ ≤ b₀ → P x = x := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp [hP]
    · have h1 : Real.log ‖x‖ ≤ a := Real.log_le_log (norm_pos_iff.mpr hx0) hx
      have h2 : factor σ a L x = 1 := by
        rw [factor, log_sq, Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hLpos.le)]
        ring
      simp [hP, h2]
  have hloc : P =ᶠ[𝓝 0] id := by
    filter_upwards [Metric.ball_mem_nhds (0 : E 2) hb₀pos] with x hx
    exact hin x (by simpa using (mem_ball_zero_iff.mp hx).le)
  refine ⟨b₀, hb₀pos, hb₀b, P, ?_, hin, ?_, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx0
    · exact contDiffAt_id.congr_of_eventuallyEq hloc
    · exact (contDiffAt_factor σ a L hx0).smul contDiffAt_id
  · intro x hx
    have h1 : Real.log b ≤ Real.log ‖x‖ := Real.log_le_log hb hx
    have h2 : factor σ a L x = σ := by
      rw [factor, log_sq, Real.smoothTransition.one_of_one_le
        ((one_le_div hLpos).mpr (by linarith))]
      ring
    simp only [hP, h2]
  · intro x hx
    have hxpos : 0 < ‖x‖ := hb₀pos.trans_le hx
    have hτ : 1 ≤ ‖x‖ / b₀ := (one_le_div hb₀pos).mpr hx
    have h1 : Real.log ‖x‖ - a ≤ ‖x‖ / b₀ - 1 := by
      rw [ha, ← Real.log_div hxpos.ne' hb₀pos.ne']
      exact Real.log_le_sub_one_of_pos (by positivity)
    have h0 : 0 ≤ Real.log ‖x‖ - a := sub_nonneg.mpr (Real.log_le_log hb₀pos hx)
    set t := (Real.log ‖x‖ - a) / L with ht
    have h2 : Real.smoothTransition t ≤ σ / 2 * (‖x‖ / b₀ - 1) := by
      calc Real.smoothTransition t ≤ K * t := transition_le hK (div_nonneg h0 hLpos.le)
        _ = K / L * (Real.log ‖x‖ - a) := by rw [ht]; ring
        _ ≤ σ / 2 * (‖x‖ / b₀ - 1) := by
          rw [hKL]
          exact mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : (1 - σ) * Real.smoothTransition t ≤ Real.smoothTransition t := by
      nlinarith [Real.smoothTransition.nonneg t]
    have h4 : (1 - σ) * Real.smoothTransition t ≤ 1 - σ := by
      nlinarith [Real.smoothTransition.le_one t]
    have h5 := one_le_mul_factor hτ h4 (h3.trans h2)
    have h6 : factor σ a L x = 1 - (1 - σ) * Real.smoothTransition t := by
      rw [factor, log_sq]
    have h7 : 0 < factor σ a L x := hσ.trans_le (le_factor hσ1 a L x)
    have h8 : ‖P x‖ = factor σ a L x * ‖x‖ := by
      simp only [hP, norm_smul, Real.norm_of_nonneg h7.le]
    rw [h8, h6]
    calc b₀ = b₀ * 1 := (mul_one _).symm
      _ ≤ b₀ * (‖x‖ / b₀ * (1 - (1 - σ) * Real.smoothTransition t)) :=
        mul_le_mul_of_nonneg_left h5 hb₀pos.le
      _ = (1 - (1 - σ) * Real.smoothTransition t) * ‖x‖ := by field_simp
  · intro x
    rcases eq_or_ne x 0 with rfl | hx0
    · refine ⟨1, 0, hσ1.le, le_rfl, le_rfl, by linarith, by simp [hP], fun v => ?_⟩
      rw [hloc.fderiv_eq]
      simp
    · set S' := deriv Real.smoothTransition ((Real.log (‖x‖ ^ 2) / 2 - a) / L) with hS'
      have hS0 : 0 ≤ S' := Real.smoothTransition.monotone.deriv_nonneg
      have hSK : S' ≤ K := (le_abs_self _).trans (hK _)
      have h1 : S' / L ≤ σ / 2 := by
        rw [← hKL]
        exact div_le_div_of_nonneg_right hSK hLpos.le
      have h2 : 0 ≤ S' / L := div_nonneg hS0 hLpos.le
      refine ⟨factor σ a L x, (1 - σ) * (S' / L), le_factor hσ1 a L x, factor_le hσ1 a L x,
        mul_nonneg (by linarith) h2, by nlinarith, rfl, fun v => ?_⟩
      have h3 := (hasFDerivAt_factor σ a L hx0).smul (hasFDerivAt_id x)
      have h4 : fderiv ℝ P x = _ := h3.fderiv
      rw [h4, ← hS']
      simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, id, innerSL_apply_apply,
        smul_eq_mul]
      module

end SurfaceEmbedding.Compression
