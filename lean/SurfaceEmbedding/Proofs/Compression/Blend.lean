-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Compression.Family
public import SurfaceEmbedding.Proofs.Compression.Form

@[expose] public section

/-!
# The blend of a map with the standard inclusion along a radial contraction

For a contraction `P`, a cutoff `χ` and a map `f` that is close to the inclusion `ι` near the centre, the
blend is `ι ∘ P + χ (f ∘ P - ι ∘ P)`. Its derivative is close to `ι ∘ DP`.
-/

namespace SurfaceEmbedding.Compression

open Set Topology Filter Paper
open scoped ContDiff

/-- Cutoff functions on all scales, with one constant for the derivatives. -/
lemma exists_cutoff : ∃ K : ℝ, 0 ≤ K ∧ ∀ b : ℝ, 0 < b → ∃ χ : E 2 → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ x, ‖x‖ ≤ b / 2 → χ x = 1) ∧ (∀ x, 3 / 4 * b ≤ ‖x‖ → χ x = 0) ∧ (∀ x, |χ x| ≤ 1) ∧
      ∀ x v, |fderiv ℝ χ x v| ≤ K / b * ‖v‖ := by
  let f : ContDiffBump (0 : E 2) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hf : ContDiff ℝ ∞ f := f.contDiff
  obtain ⟨K, hK⟩ := (hf.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (f.hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨K, (norm_nonneg _).trans (hK 0), fun b hb => ⟨fun x => f (b⁻¹ • x),
    hf.comp (contDiff_const_smul _), fun x hx => ?_, fun x hx => ?_, fun x => ?_, fun x v => ?_⟩⟩
  · refine f.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ?_)
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hb).le, inv_mul_le_iff₀ hb]
    change ‖x‖ ≤ b * (1 / 2)
    linarith
  · refine f.zero_of_le_dist ?_
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hb).le, le_inv_mul_iff₀ hb]
    change b * (3 / 4) ≤ ‖x‖
    linarith
  · rw [abs_of_nonneg f.nonneg]
    exact f.le_one
  · have h1 : HasFDerivAt (fun x : E 2 => b⁻¹ • x) (b⁻¹ • ContinuousLinearMap.id ℝ (E 2)) x :=
      (hasFDerivAt_id x).const_smul b⁻¹
    have h2 := ((hf.differentiable (by simp)) (b⁻¹ • x)).hasFDerivAt.comp x h1
    have h3 : fderiv ℝ (fun x : E 2 => f (b⁻¹ • x)) x = _ := h2.fderiv
    rw [h3]
    calc |fderiv ℝ f (b⁻¹ • x) (b⁻¹ • v)| ≤ ‖fderiv ℝ f (b⁻¹ • x)‖ * ‖b⁻¹ • v‖ := by
          rw [← Real.norm_eq_abs]
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * ‖b⁻¹ • v‖ := mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _)
      _ = K / b * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hb).le]
        ring

/-- The blend of `f` with the inclusion. -/
noncomputable def blend (P : E 2 → E 2) (χ : E 2 → ℝ) (f : E 2 → E 4) (x : E 2) : E 4 :=
  inclL (P x) + χ x • (f (P x) - inclL (P x))

lemma fderiv_blend {P : E 2 → E 2} {χ : E 2 → ℝ} {f : E 2 → E 4} {x : E 2}
    (hP : DifferentiableAt ℝ P x) (hχ : DifferentiableAt ℝ χ x) (hf : DifferentiableAt ℝ f (P x))
    (v : E 2) : fderiv ℝ (blend P χ f) x v = inclL (fderiv ℝ P x v) +
      (χ x • (fderiv ℝ f (P x) - inclL) (fderiv ℝ P x v) +
        fderiv ℝ χ x v • (f (P x) - inclL (P x))) := by
  have h1 := inclL.hasFDerivAt.comp x hP.hasFDerivAt
  have h2 := hf.hasFDerivAt.comp x hP.hasFDerivAt
  have h3 : fderiv ℝ (blend P χ f) x = _ := (h1.add (hχ.hasFDerivAt.smul (h2.sub h1))).fderiv
  rw [h3]
  simp

/-- The data for the blend on the scale `b`. -/
structure BlendData (σ b C K : ℝ) (P : E 2 → E 2) (χ : E 2 → ℝ) (f : E 2 → E 4) : Prop where
  σ_pos : 0 < σ
  σ_lt : σ < 1
  b_pos : 0 < b
  C_nonneg : 0 ≤ C
  K_nonneg : 0 ≤ K
  small : C * (1 + K) * b ≤ σ / 4
  small' : C * (1 + K) * b ≤ (1 - σ) / 4
  smooth_P : ContDiff ℝ ∞ P
  outer : ∀ x, b / 4 ≤ ‖x‖ → P x = σ • x
  radial : ∀ x, ∃ m c : ℝ, σ ≤ m ∧ m ≤ 1 ∧ 0 ≤ c ∧ c ≤ σ / 2 ∧ P x = m • x ∧
    ∀ v, fderiv ℝ P x v = m • v - (c * (inner ℝ x v / ‖x‖ ^ 2)) • x
  smooth_χ : ContDiff ℝ ∞ χ
  one : ∀ x, ‖x‖ ≤ b / 2 → χ x = 1
  zero : ∀ x, 3 / 4 * b ≤ ‖x‖ → χ x = 0
  bound : ∀ x, |χ x| ≤ 1
  bound_deriv : ∀ x v, |fderiv ℝ χ x v| ≤ K / b * ‖v‖
  smooth_f : ∀ x, ‖x‖ ≤ b → ContDiffAt ℝ ∞ f x
  value : ∀ x, ‖x‖ ≤ b → ‖f x - inclL x‖ ≤ C * ‖x‖ ^ 2
  deriv : ∀ x, ‖x‖ ≤ b → ‖fderiv ℝ f x - inclL‖ ≤ C * ‖x‖

namespace BlendData

variable {σ b C K : ℝ} {P : E 2 → E 2} {χ : E 2 → ℝ} {f : E 2 → E 4}

lemma norm_P_le (h : BlendData σ b C K P χ f) (x : E 2) : ‖P x‖ ≤ ‖x‖ := by
  obtain ⟨m, c, hm, hm1, -, -, hPx, -⟩ := h.radial x
  rw [hPx, norm_smul, Real.norm_of_nonneg (h.σ_pos.le.trans hm)]
  exact mul_le_of_le_one_left (norm_nonneg _) hm1

lemma norm_dP_le (h : BlendData σ b C K P χ f) (x v : E 2) : ‖fderiv ℝ P x v‖ ≤ ‖v‖ := by
  obtain ⟨m, c, hm, hm1, hc, hc1, -, hd⟩ := h.radial x
  have hσ := h.σ_pos
  rw [hd]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [smul_zero, sub_zero, norm_smul, Real.norm_of_nonneg (hσ.le.trans hm)]
    exact mul_le_of_le_one_left (norm_nonneg _) hm1
  · have h1 : ∀ i, ∑ j, (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * x j = x i := fun i => by
      simp [Matrix.one_apply]
    have h2 := qf_compress (A := 1) (B := 1) (by simp) (by simp) hx h1 h1 hc (by linarith) hm1
      (fun z => by
        rw [qf_one]
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by linarith) hm1)) v
    rw [qf_one, qf_one] at h2
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

lemma inner_dP_ge (h : BlendData σ b C K P χ f) (x v : E 2) :
    σ / 2 * ‖v‖ ^ 2 ≤ inner ℝ v (fderiv ℝ P x v) := by
  obtain ⟨m, c, hm, hm1, hc, hc1, -, hd⟩ := h.radial x
  have h1 : inner ℝ x v / ‖x‖ ^ 2 * inner ℝ x v ≤ ‖v‖ ^ 2 := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx2 : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
      rw [div_mul_eq_mul_div, div_le_iff₀ hx2]
      have h2 := real_inner_mul_inner_self_le x v
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h2
      linarith
  rw [hd, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm x v]
  have h3 := mul_le_mul_of_nonneg_left h1 hc
  have h4 : 0 ≤ ‖v‖ ^ 2 := by positivity
  nlinarith

lemma eventuallyEq_outer (h : BlendData σ b C K P χ f) {x : E 2} (hx : 3 / 4 * b < ‖x‖) :
    blend P χ f =ᶠ[𝓝 x] fun y => inclL (P y) := by
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
  simp [blend, h.zero y (le_of_lt hy)]

lemma eventuallyEq_inner (h : BlendData σ b C K P χ f) {x : E 2} (hx : ‖x‖ < b / 2) :
    blend P χ f =ᶠ[𝓝 x] f ∘ P := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
  simp [blend, h.one y (le_of_lt hy)]

lemma contDiff_blend (h : BlendData σ b C K P χ f) : ContDiff ℝ ∞ (blend P χ f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have hP : ContDiffAt ℝ ∞ (fun y => inclL (P y)) x := inclL.contDiff.contDiffAt.comp x
    h.smooth_P.contDiffAt
  rcases le_or_gt ‖x‖ b with hx | hx
  · have h1 : ContDiffAt ℝ ∞ (f ∘ P) x :=
      (h.smooth_f _ ((h.norm_P_le x).trans hx)).comp x h.smooth_P.contDiffAt
    exact hP.add (h.smooth_χ.contDiffAt.smul (h1.sub hP))
  · exact hP.congr_of_eventuallyEq (h.eventuallyEq_outer (by linarith [h.b_pos]))

/-- The derivative of the blend is close to the derivative of the contraction. -/
lemma norm_error_le (h : BlendData σ b C K P χ f) (x v : E 2) :
    ‖fderiv ℝ (blend P χ f) x v - inclL (fderiv ℝ P x v)‖ ≤ C * (1 + K) * b * ‖v‖ := by
  have hb := h.b_pos
  have hC := h.C_nonneg
  have hK := h.K_nonneg
  have hPd : DifferentiableAt ℝ P x := h.smooth_P.contDiffAt.differentiableAt (by simp)
  rcases le_or_gt ‖x‖ b with hx | hx
  · have hPx : ‖P x‖ ≤ b := (h.norm_P_le x).trans hx
    rw [fderiv_blend hPd (h.smooth_χ.contDiffAt.differentiableAt (by simp))
      ((h.smooth_f _ hPx).differentiableAt (by simp)), add_sub_cancel_left]
    have h1 : ‖χ x • (fderiv ℝ f (P x) - inclL) (fderiv ℝ P x v)‖ ≤ C * b * ‖v‖ := by
      rw [norm_smul]
      calc ‖χ x‖ * ‖(fderiv ℝ f (P x) - inclL) (fderiv ℝ P x v)‖
          ≤ 1 * (C * b * ‖v‖) := by
            refine mul_le_mul (h.bound x) ?_ (norm_nonneg _) zero_le_one
            refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            exact mul_le_mul ((h.deriv _ hPx).trans (mul_le_mul_of_nonneg_left hPx hC))
              (h.norm_dP_le x v) (norm_nonneg _) (by positivity)
        _ = C * b * ‖v‖ := one_mul _
    have h2 : ‖fderiv ℝ χ x v • (f (P x) - inclL (P x))‖ ≤ C * K * b * ‖v‖ := by
      rw [norm_smul]
      calc ‖fderiv ℝ χ x v‖ * ‖f (P x) - inclL (P x)‖ ≤ K / b * ‖v‖ * (C * b ^ 2) := by
            refine mul_le_mul (h.bound_deriv x v) ?_ (norm_nonneg _) (by positivity)
            exact (h.value _ hPx).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hPx 2) hC)
        _ = C * K * b * ‖v‖ := by field_simp
    calc _ ≤ C * b * ‖v‖ + C * K * b * ‖v‖ := (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = C * (1 + K) * b * ‖v‖ := by ring
  · have h1 : fderiv ℝ (blend P χ f) x = inclL.comp (fderiv ℝ P x) := by
      rw [(h.eventuallyEq_outer (by linarith)).fderiv_eq]
      exact (inclL.hasFDerivAt.comp x hPd.hasFDerivAt).fderiv
    rw [h1, ContinuousLinearMap.comp_apply, sub_self, norm_zero]
    positivity

/-- The first two components of the derivative have a positive symmetric part. -/
lemma monotone (h : BlendData σ b C K P χ f) (x : E 2) {v : E 2} (hv : v ≠ 0) :
    0 < inner ℝ v (firstTwo (fderiv ℝ (blend P χ f) x v)) := by
  have hv2 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
  set w := fderiv ℝ (blend P χ f) x v - inclL (fderiv ℝ P x v) with hw
  have h1 : fderiv ℝ (blend P χ f) x v = inclL (fderiv ℝ P x v) + w := by rw [hw]; abel
  rw [inner_firstTwo, h1, inner_add_right, inner_inclL]
  have h2 : -(‖v‖ * ‖w‖) ≤ inner ℝ (inclL v) w := by
    have := (abs_le.mp (abs_real_inner_le_norm (inclL v) w)).1
    rwa [norm_inclL] at this
  have h3 : ‖v‖ * ‖w‖ ≤ σ / 4 * ‖v‖ ^ 2 := by
    calc ‖v‖ * ‖w‖ ≤ ‖v‖ * (σ / 4 * ‖v‖) := mul_le_mul_of_nonneg_left
          ((h.norm_error_le x v).trans (mul_le_mul_of_nonneg_right h.small (norm_nonneg _)))
          (norm_nonneg _)
      _ = σ / 4 * ‖v‖ ^ 2 := by ring
  have h4 := h.inner_dP_ge x v
  have h5 := mul_pos h.σ_pos hv2
  linarith

lemma C_mul_b_le (h : BlendData σ b C K P χ f) : C * b ≤ (1 - σ) / 4 := by
  have h1 : 0 ≤ C * b * K := mul_nonneg (mul_nonneg h.C_nonneg h.b_pos.le) h.K_nonneg
  linarith [h.small']

lemma norm_blend_le (h : BlendData σ b C K P χ f) (x : E 2) : ‖blend P χ f x‖ ≤ 2 * ‖x‖ := by
  have hb := h.b_pos
  rcases le_or_gt ‖x‖ b with hx | hx
  · have hPx := h.norm_P_le x
    have h1 : ‖χ x • (f (P x) - inclL (P x))‖ ≤ 1 * (C * ‖x‖ ^ 2) := by
      rw [norm_smul]
      refine mul_le_mul (h.bound x) ?_ (norm_nonneg _) zero_le_one
      exact (h.value _ (hPx.trans hx)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hPx 2) h.C_nonneg)
    have h2 : C * ‖x‖ ^ 2 ≤ ‖x‖ := by
      have h3 : C * ‖x‖ ≤ 1 := by
        linarith [mul_le_mul_of_nonneg_left hx h.C_nonneg, h.C_mul_b_le, h.σ_pos]
      nlinarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg x)]
    calc ‖blend P χ f x‖ ≤ ‖inclL (P x)‖ + ‖χ x • (f (P x) - inclL (P x))‖ := norm_add_le _ _
      _ ≤ ‖x‖ + 1 * (C * ‖x‖ ^ 2) := add_le_add ((norm_inclL _).trans_le hPx) h1
      _ ≤ 2 * ‖x‖ := by linarith
  · rw [(h.eventuallyEq_outer (by linarith : 3 / 4 * b < ‖x‖)).eq_of_nhds, norm_inclL]
    linarith [h.norm_P_le x, norm_nonneg x]

/-- In the outer ring the derivative is close to the multiplication by `σ`. -/
lemma norm_fderiv_ring (h : BlendData σ b C K P χ f) {x : E 2} (hx : b / 2 ≤ ‖x‖) (v : E 2) :
    ‖fderiv ℝ (blend P χ f) x v‖ ≤ (σ + (1 - σ) / 4) * ‖v‖ := by
  have hb := h.b_pos
  have h1 : P =ᶠ[𝓝 x] fun y => σ • y := by
    have hx' : b / 4 < ‖x‖ := by linarith
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx'] with y hy
    exact h.outer y (le_of_lt hy)
  have h2 : fderiv ℝ P x v = σ • v := by
    have h3 : HasFDerivAt (fun y : E 2 => σ • y) (σ • ContinuousLinearMap.id ℝ (E 2)) x :=
      (hasFDerivAt_id x).const_smul σ
    rw [h1.fderiv_eq, h3.fderiv]
    simp
  have h4 := (h.norm_error_le x v).trans (mul_le_mul_of_nonneg_right h.small' (norm_nonneg _))
  calc ‖fderiv ℝ (blend P χ f) x v‖
      = ‖inclL (fderiv ℝ P x v) + (fderiv ℝ (blend P χ f) x v - inclL (fderiv ℝ P x v))‖ := by
        congr 1; abel
    _ ≤ ‖inclL (fderiv ℝ P x v)‖ + (1 - σ) / 4 * ‖v‖ := (norm_add_le _ _).trans (by gcongr)
    _ = (σ + (1 - σ) / 4) * ‖v‖ := by
      rw [norm_inclL, h2, norm_smul, Real.norm_of_nonneg h.σ_pos.le]
      ring

/-- Inside, the blend is `f ∘ P`. -/
lemma fderiv_inner (h : BlendData σ b C K P χ f) {x : E 2} (hx : ‖x‖ < b / 2) (v : E 2) :
    fderiv ℝ (blend P χ f) x v = fderiv ℝ f (P x) (fderiv ℝ P x v) := by
  have hPx : ‖P x‖ ≤ b := by linarith [h.norm_P_le x, h.b_pos]
  rw [(h.eventuallyEq_inner hx).fderiv_eq, fderiv_comp x
    ((h.smooth_f _ hPx).differentiableAt (by simp))
    (h.smooth_P.contDiffAt.differentiableAt (by simp))]
  rfl

end BlendData

end SurfaceEmbedding.Compression
