-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Expansion.Quantity
public import SurfaceEmbedding.Proofs.RealizationCq.Normal
public import SurfaceEmbedding.Proofs.ObliqueInjectivity.Hessian

@[expose] public section

/-!
# The linear algebra of a velocity loop

For a velocity loop `V` with mean `v` and radius `R` let `w = V - v` and `M = 1 - R⁻² avg(w ⊗ w)`. The matrix `M` is
positive definite, since a periodic loop on a sphere with `⟨q, V⟩ = ±R|q|` for all phases has `⟨q, v⟩ ≠ 0`. So for every
function `ρ` of the phase there is `W` in the plane of the loop with mean zero such that `⟨V, W⟩ - ρ` is constant.
-/

namespace SurfaceEmbedding.Expansion

open Set Topology Filter Manifold
open scoped ContDiff Manifold
open RealizationCq (osc contDiffOn_osc osc_periodic contDiffOn_loopMean cols cols_injective cols_e0 cols_e1
  gramDet gramDet_pos)

section Continuity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {u v : ℝ → X}

theorem cont_smul {r : ℝ → ℝ} (hr : Continuous r) (hu : Continuous u) : Continuous fun t => r t • u t :=
  hr.smul hu

theorem cont_const_smul (r : ℝ) (hu : Continuous u) : Continuous fun t => r • u t := hu.const_smul r

omit [NormedSpace ℝ X] in
theorem cont_add (hu : Continuous u) (hv : Continuous v) : Continuous fun t => u t + v t := hu.add hv

theorem cont_inner {u : ℝ → E 4} (hu : Continuous u) (q : E 4) :
    Continuous fun t => (inner ℝ (u t) q : ℝ) := hu.inner continuous_const

end Continuity

section Dual

/-- The Gram determinant of the derivatives `Y = G_y` and `C = G_yy` of a 2-jet. -/
noncomputable def gramYC (j : PosJet) : ℝ :=
  inner ℝ (j.2 1) (j.2 1) * inner ℝ (j.2 4) (j.2 4) - inner ℝ (j.2 1) (j.2 4) ^ 2

/-- The vector in `span(Y, C)` with the products `1` with `Y` and `0` with `C`. -/
noncomputable def dualY (j : PosJet) : E 4 :=
  (gramYC j)⁻¹ • ((inner ℝ (j.2 4) (j.2 4) : ℝ) • j.2 1 - (inner ℝ (j.2 1) (j.2 4) : ℝ) • j.2 4)

/-- The vector in `span(Y, C)` with the products `0` with `Y` and `1` with `C`. -/
noncomputable def dualC (j : PosJet) : E 4 :=
  (gramYC j)⁻¹ • ((inner ℝ (j.2 1) (j.2 1) : ℝ) • j.2 4 - (inner ℝ (j.2 1) (j.2 4) : ℝ) • j.2 1)

variable {j : PosJet}

theorem gramYC_pos (h : LinearIndependent ℝ ![j.2 1, j.2 4]) : 0 < gramYC j := by
  have h1 := gramDet_pos (cols_injective h)
  rwa [gramDet, cols_e0, cols_e1] at h1

theorem inner_Y_dualY (h : LinearIndependent ℝ ![j.2 1, j.2 4]) : inner ℝ (j.2 1) (dualY j) = 1 := by
  have h1 := (gramYC_pos h).ne'
  rw [dualY, real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    inv_mul_eq_one₀ h1, gramYC]
  ring

theorem inner_C_dualY : inner ℝ (j.2 4) (dualY j) = 0 := by
  rw [dualY, real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (j.2 1) (j.2 4)]
  ring

theorem inner_Y_dualC : inner ℝ (j.2 1) (dualC j) = 0 := by
  rw [dualC, real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  ring

theorem inner_C_dualC (h : LinearIndependent ℝ ![j.2 1, j.2 4]) : inner ℝ (j.2 4) (dualC j) = 1 := by
  have h1 := (gramYC_pos h).ne'
  rw [dualC, real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    inv_mul_eq_one₀ h1, gramYC, real_inner_comm (j.2 1) (j.2 4)]
  ring

theorem contDiff_jet_comp (k : Fin 5) : ContDiff ℝ ∞ fun j : PosJet => j.2 k :=
  contDiff_pi.1 contDiff_snd k

theorem contDiff_jet_inner (k l : Fin 5) : ContDiff ℝ ∞ fun j : PosJet => (inner ℝ (j.2 k) (j.2 l) : ℝ) :=
  (contDiff_jet_comp k).inner ℝ (contDiff_jet_comp l)

variable {N : Set PosJet} (hN : ∀ j ∈ N, LinearIndependent ℝ ![j.2 1, j.2 4])

include hN

theorem contDiffOn_gram_inv : ContDiffOn ℝ ∞ (fun j => (gramYC j)⁻¹) N :=
  ContDiffOn.inv (((contDiff_jet_inner 1 1).mul (contDiff_jet_inner 4 4)).sub
    ((contDiff_jet_inner 1 4).pow 2)).contDiffOn fun j hj => (gramYC_pos (hN j hj)).ne'

theorem contDiffOn_dualY : ContDiffOn ℝ ∞ dualY N :=
  (contDiffOn_gram_inv hN).smul (((contDiff_jet_inner 4 4).smul (contDiff_jet_comp 1)).sub
    ((contDiff_jet_inner 1 4).smul (contDiff_jet_comp 4))).contDiffOn

theorem contDiffOn_dualC : ContDiffOn ℝ ∞ dualC N :=
  (contDiffOn_gram_inv hN).smul (((contDiff_jet_inner 1 1).smul (contDiff_jet_comp 4)).sub
    ((contDiff_jet_inner 1 4).smul (contDiff_jet_comp 1))).contDiffOn

end Dual

section Loop

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {F : M → E 4} {d : CoordDisk M}
  {a : M → ℝ} (V : VelocityLoop F d a) {j : PosJet}

/-- The square of the radius of the loop. -/
noncomputable def radSq (_ : VelocityLoop F d a) (j : PosJet) : ℝ :=
  ‖loopMean j‖ ^ 2 + a (d.coord.symm j.1) ^ 2

theorem continuous_loop (hj : j ∈ V.N) : Continuous (V.V j) :=
  continuous_slice (g := fun q : PosJet × ℝ => V.V q.1 q.2) V.smooth.continuousOn hj

theorem continuous_osc (hj : j ∈ V.N) : Continuous (osc V j) :=
  (continuous_loop V hj).sub continuous_const

theorem mean_loop (hj : j ∈ V.N) : mean (V.V j) = loopMean j := V.average j hj

theorem mean_osc (hj : j ∈ V.N) : mean (osc V j) = 0 := by
  have h1 := mean_sub_const (continuous_loop V hj) (loopMean j)
  rw [mean_loop V hj, sub_self] at h1
  exact h1

theorem mean_inner {u : ℝ → E 4} (hu : Continuous u) (q : E 4) :
    mean (fun θ => (inner ℝ q (u θ) : ℝ)) = inner ℝ q (mean u) := mean_clm (innerSL ℝ q) hu

/-- The covariance operator of the loop. -/
noncomputable def cov (j : PosJet) : E 4 →L[ℝ] E 4 :=
  mean fun θ => (innerSL ℝ (osc V j θ)).smulRight (osc V j θ)

theorem contDiffOn_tens : ContDiffOn ℝ ∞ (fun w : PosJet × ℝ =>
    (innerSL ℝ (osc V w.1 w.2)).smulRight (osc V w.1 w.2)) (V.N ×ˢ univ) :=
  ((innerSL ℝ).contDiff.comp_contDiffOn (contDiffOn_osc V)).smulRight (contDiffOn_osc V)

theorem continuous_tens (hj : j ∈ V.N) :
    Continuous fun θ => (innerSL ℝ (osc V j θ)).smulRight (osc V j θ) :=
  continuous_slice (contDiffOn_tens V).continuousOn hj

theorem cov_apply (hj : j ∈ V.N) (q : E 4) :
    cov V j q = mean fun θ => (inner ℝ (osc V j θ) q : ℝ) • osc V j θ := by
  have : CompleteSpace (E 4 →L[ℝ] E 4) := FiniteDimensional.complete ℝ _
  exact (mean_clm (ContinuousLinearMap.apply ℝ (E 4) q) (continuous_tens V hj)).symm

theorem continuous_cov (hj : j ∈ V.N) (q : E 4) :
    Continuous fun θ => (inner ℝ (osc V j θ) q : ℝ) • osc V j θ :=
  cont_smul (cont_inner (continuous_osc V hj) q) (continuous_osc V hj)

/-- The operator `1 - R⁻² avg(w ⊗ w)`. -/
noncomputable def covOp (j : PosJet) : E 4 →L[ℝ] E 4 :=
  ContinuousLinearMap.id ℝ (E 4) - (radSq V j)⁻¹ • cov V j

theorem covOp_apply (q : E 4) : covOp V j q = q - (radSq V j)⁻¹ • cov V j q := rfl

/-- A continuous nonnegative function with mean zero vanishes on the period. -/
theorem eq_zero_of_mean {u : ℝ → ℝ} (hu : Continuous u) (h0 : ∀ θ, 0 ≤ u θ) (h : mean u = 0) :
    ∀ θ ∈ Icc 0 (2 * Real.pi), u θ = 0 := by
  have h1 : ∫ t in (0 : ℝ)..(2 * Real.pi), u t = 0 := by
    rw [mean, smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero two_pi_ne)
  by_contra! h2
  obtain ⟨θ, hθ, hθ0⟩ := h2
  have h3 := intervalIntegral.integral_pos Real.two_pi_pos hu.continuousOn (fun t _ => h0 t)
    ⟨θ, hθ, lt_of_le_of_ne (h0 θ) hθ0.symm⟩
  exact h3.ne' h1

/-- A function that is never zero has a nonzero mean. -/
theorem mean_ne_zero {u : ℝ → ℝ} (hu : Continuous u) (h0 : ∀ θ ∈ Icc 0 (2 * Real.pi), u θ ≠ 0) :
    mean u ≠ 0 := by
  have hc : IsPreconnected (Icc (0 : ℝ) (2 * Real.pi)) := isPreconnected_Icc
  have h2 : (∀ θ ∈ Icc 0 (2 * Real.pi), 0 < u θ) ∨ ∀ θ ∈ Icc 0 (2 * Real.pi), u θ < 0 := by
    by_contra! h3
    obtain ⟨⟨s, hs, hs0⟩, t, ht, ht0⟩ := h3
    obtain ⟨r, hr, hr0⟩ := hc.intermediate_value hs ht hu.continuousOn ⟨hs0, ht0⟩
    exact h0 r hr hr0
  rw [mean, smul_eq_mul]
  refine mul_ne_zero (inv_ne_zero two_pi_ne) ?_
  rcases h2 with h2 | h2
  · exact (intervalIntegral.intervalIntegral_pos_of_pos_on (hu.intervalIntegrable _ _)
      (fun θ hθ => h2 θ (Ioo_subset_Icc_self hθ)) Real.two_pi_pos).ne'
  · have h3 := intervalIntegral.intervalIntegral_pos_of_pos_on (hu.neg.intervalIntegrable _ _)
      (fun θ hθ => neg_pos.2 (h2 θ (Ioo_subset_Icc_self hθ))) Real.two_pi_pos
    have h4 := intervalIntegral.integral_neg (f := u) (a := 0) (b := 2 * Real.pi) (μ := MeasureTheory.volume)
    exact (neg_pos.1 (h3.trans_eq h4)).ne

theorem inner_cov (hj : j ∈ V.N) (q : E 4) :
    inner ℝ q (cov V j q) = mean (fun θ => (inner ℝ q (V.V j θ) : ℝ) ^ 2) - inner ℝ q (loopMean j) ^ 2 := by
  have hV := continuous_loop V hj
  have h1 : Continuous fun θ => (inner ℝ q (V.V j θ) : ℝ) := continuous_const.inner hV
  have h1' : Continuous fun θ => (inner ℝ q (V.V j θ) : ℝ) ^ 2 := h1.pow 2
  have h1'' : Continuous fun θ => (-2 * inner ℝ q (loopMean j) : ℝ) • (inner ℝ q (V.V j θ) : ℝ) :=
    cont_const_smul _ h1
  rw [cov_apply V hj, ← mean_inner (continuous_cov V hj q)]
  have h2 : ∀ θ, (inner ℝ q ((inner ℝ (osc V j θ) q : ℝ) • osc V j θ) : ℝ) =
      (inner ℝ q (V.V j θ) ^ 2 + (-2 * inner ℝ q (loopMean j)) • inner ℝ q (V.V j θ)) -
        -inner ℝ q (loopMean j) ^ 2 := by
    intro θ
    rw [real_inner_smul_right, real_inner_comm, osc, inner_sub_right, smul_eq_mul]
    ring
  simp only [h2]
  rw [mean_sub_const (cont_add h1' h1''), mean_add h1' h1'', mean_smul, mean_inner hV, mean_loop V hj, smul_eq_mul]
  ring

theorem covOp_pos (hj : j ∈ V.N) {q : E 4} (hq : q ≠ 0) : 0 < (inner ℝ q (covOp V j q) : ℝ) := by
  have hR : 0 < radSq V j := V.radius_pos j hj
  have hV := continuous_loop V hj
  have h1 : Continuous fun θ => (inner ℝ q (V.V j θ) : ℝ) := continuous_const.inner hV
  have hq2 : 0 < ‖q‖ ^ 2 := by positivity
  have h3 : ∀ θ, 0 ≤ radSq V j * ‖q‖ ^ 2 - (inner ℝ q (V.V j θ) : ℝ) ^ 2 := by
    intro θ
    have h4 := abs_real_inner_le_norm q (V.V j θ)
    have h5 := pow_le_pow_left₀ (abs_nonneg _) h4 2
    rw [sq_abs, mul_pow, V.norm_sq j hj] at h5
    rw [radSq]
    linarith
  set u : ℝ → ℝ := fun θ => radSq V j * ‖q‖ ^ 2 - (inner ℝ q (V.V j θ) : ℝ) ^ 2 with hu
  have hc : Continuous u := continuous_const.sub (h1.pow 2)
  have h4 : mean u = radSq V j * ‖q‖ ^ 2 - mean fun θ => (inner ℝ q (V.V j θ) : ℝ) ^ 2 := by
    have h5 := mean_add (u := fun _ => radSq V j * ‖q‖ ^ 2)
      (v := fun θ => (-1 : ℝ) • (inner ℝ q (V.V j θ) : ℝ) ^ 2) continuous_const
      (cont_const_smul (u := fun θ => (inner ℝ q (V.V j θ) : ℝ) ^ 2) _ (h1.pow 2))
    rw [mean_const, mean_smul] at h5
    have h6 : u = fun θ => radSq V j * ‖q‖ ^ 2 + (-1 : ℝ) • (inner ℝ q (V.V j θ) : ℝ) ^ 2 := by
      funext θ
      simp only [hu, smul_eq_mul]
      ring
    rw [h6, h5, smul_eq_mul]
    ring
  have h5 : radSq V j * inner ℝ q (covOp V j q) = mean u + inner ℝ q (loopMean j) ^ 2 := by
    rw [covOp_apply, inner_sub_right, real_inner_smul_right, inner_cov V hj, h4,
      real_inner_self_eq_norm_sq]
    field_simp
    ring
  have h6 : 0 ≤ mean u := by
    rw [mean, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 Real.two_pi_pos.le)
      (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun t _ => h3 t)
  have h7 : 0 < mean u + (inner ℝ q (loopMean j) : ℝ) ^ 2 := by
    refine lt_of_le_of_ne (add_nonneg h6 (sq_nonneg _)) fun h8 => ?_
    have h9 : mean u = 0 := by nlinarith [sq_nonneg (inner ℝ q (loopMean j) : ℝ)]
    have h10 : (inner ℝ q (loopMean j) : ℝ) = 0 := by
      rw [h9, zero_add] at h8
      exact pow_eq_zero_iff two_ne_zero |>.1 h8.symm
    refine mean_ne_zero h1 (fun θ hθ h11 => ?_) ((mean_inner hV q).trans (by rw [mean_loop V hj, h10]))
    have h12 := eq_zero_of_mean hc h3 h9 θ hθ
    simp only [hu, h11] at h12
    nlinarith [mul_pos hR hq2]
  rw [← h5] at h7
  exact (pos_iff_pos_of_mul_pos h7).1 hR

/-- The inverse of the operator `1 - R⁻² avg(w ⊗ w)`. -/
noncomputable def covInv (j : PosJet) : E 4 →L[ℝ] E 4 := (covOp V j).inverse

theorem exists_covEquiv (hj : j ∈ V.N) : ∃ T : E 4 ≃L[ℝ] E 4, (T : E 4 →L[ℝ] E 4) = covOp V j := by
  have h1 : Function.Injective (covOp V j).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    by_contra h2
    have h3 := covOp_pos V hj h2
    have h4 : covOp V j q = 0 := hq
    rw [h4, inner_zero_right] at h3
    exact h3.false
  exact ⟨(LinearEquiv.ofInjectiveEndo _ h1).toContinuousLinearEquiv, by ext q : 1; rfl⟩

theorem covOp_covInv (hj : j ∈ V.N) (b : E 4) : covOp V j (covInv V j b) = b := by
  obtain ⟨T, hT⟩ := exists_covEquiv V hj
  rw [covInv, ← hT, ContinuousLinearMap.inverse_equiv]
  exact T.apply_symm_apply b

theorem contDiffOn_radSq (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a) : ContDiffOn ℝ ∞ (radSq V) V.N := by
  have h1 : ContDiffOn ℝ ∞ (fun j : PosJet => a (d.coord.symm j.1)) V.N :=
    (contDiffOn_read_real ha d.coord_mem).comp contDiffOn_fst V.N_subset
  exact ((contDiffOn_loopMean V).norm_sq ℝ).add (h1.pow 2)

theorem contDiffOn_radSq_inv (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a) :
    ContDiffOn ℝ ∞ (fun j => (radSq V j)⁻¹) V.N :=
  (contDiffOn_radSq V ha).inv fun j hj => (V.radius_pos j hj).ne'

theorem contDiffOn_covOp (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a) : ContDiffOn ℝ ∞ (covOp V) V.N := by
  have h3 : ContDiffOn ℝ ∞ (cov V) V.N :=
    (contDiffOn_integral V.isOpen_N (contDiffOn_tens V) 0 (2 * Real.pi)).const_smul (2 * Real.pi)⁻¹
  exact contDiffOn_const.sub ((contDiffOn_radSq_inv V ha).smul h3)

theorem contDiffOn_covInv (ha : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ a) : ContDiffOn ℝ ∞ (covInv V) V.N := by
  intro j hj
  obtain ⟨T, hT⟩ := exists_covEquiv V hj
  have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse (M := E 4) (M₂ := E 4) (R := ℝ)) (covOp V j) := by
    rw [← hT]
    exact contDiffAt_map_inverse T
  exact h1.comp_contDiffWithinAt j (contDiffOn_covOp V ha j hj)

end Loop

section Solve

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {F : M → E 4} {d : CoordDisk M}
  {a : M → ℝ} (V : VelocityLoop F d a) {j : PosJet}

/-- The vector `m = M⁻¹ avg(ρ V)`. -/
noncomputable def solM (j : PosJet) (ρ : ℝ → ℝ) : E 4 := covInv V j (mean fun θ => ρ θ • V.V j θ)

/-- The solution `W = R⁻² ((ρ + R⁻² ⟨w, m⟩) V - m)`. -/
noncomputable def solW (j : PosJet) (ρ : ℝ → ℝ) (θ : ℝ) : E 4 :=
  (radSq V j)⁻¹ • ((ρ θ + (radSq V j)⁻¹ * inner ℝ (osc V j θ) (solM V j ρ)) • V.V j θ - solM V j ρ)

variable {ρ : ℝ → ℝ}

theorem solM_eq (hj : j ∈ V.N) (ρ : ℝ → ℝ) :
    solM V j ρ = (mean fun θ => ρ θ • V.V j θ) + (radSq V j)⁻¹ • cov V j (solM V j ρ) := by
  have h1 := covOp_covInv V hj (mean fun θ => ρ θ • V.V j θ)
  rw [covOp_apply] at h1
  exact sub_eq_iff_eq_add.1 h1

theorem inner_osc_eq_zero (hj : j ∈ V.N) (θ : ℝ) :
    inner ℝ (j.2 1) (osc V j θ) = 0 ∧ inner ℝ (j.2 4) (osc V j θ) = 0 :=
  Oblique.mem_loopPlane.1 (sub_mem (V.mem_plane j hj θ) (Submodule.starProjection_apply_mem _ _))

theorem solM_mem (hj : j ∈ V.N) (hρ : Continuous ρ) : solM V j ρ ∈ loopPlane j := by
  have hV : Continuous fun θ => ρ θ • V.V j θ := hρ.smul (continuous_loop V hj)
  have key : ∀ q : E 4, (∀ θ, inner ℝ q (V.V j θ) = 0) → (∀ θ, inner ℝ q (osc V j θ) = 0) →
      inner ℝ q (solM V j ρ) = 0 := by
    intro q h1 h2
    rw [solM_eq V hj, inner_add_right, real_inner_smul_right, cov_apply V hj,
      ← mean_inner hV, ← mean_inner (continuous_cov V hj _)]
    simp only [real_inner_smul_right, h1, h2, mul_zero, mean_zero, add_zero]
  exact Oblique.mem_loopPlane.2
    ⟨key _ (fun θ => (Oblique.mem_loopPlane.1 (V.mem_plane j hj θ)).1) fun θ =>
      (inner_osc_eq_zero V hj θ).1,
    key _ (fun θ => (Oblique.mem_loopPlane.1 (V.mem_plane j hj θ)).2) fun θ =>
      (inner_osc_eq_zero V hj θ).2⟩

theorem solW_mem (hj : j ∈ V.N) (hρ : Continuous ρ) (θ : ℝ) : solW V j ρ θ ∈ loopPlane j :=
  Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (V.mem_plane j hj θ)) (solM_mem V hj hρ))

theorem mean_solW (hj : j ∈ V.N) (hρ : Continuous ρ) : mean (solW V j ρ) = 0 := by
  have hV := continuous_loop V hj
  have hw := continuous_osc V hj
  set m := solM V j ρ with hm
  have hi : Continuous fun θ => (inner ℝ (osc V j θ) m : ℝ) := cont_inner hw m
  have h1 : mean (fun θ => (inner ℝ (osc V j θ) m : ℝ) • V.V j θ) = cov V j m := by
    have h2 : ∀ θ, (inner ℝ (osc V j θ) m : ℝ) • V.V j θ =
        (inner ℝ (osc V j θ) m : ℝ) • osc V j θ + (inner ℝ (osc V j θ) m : ℝ) • loopMean j := by
      intro θ
      rw [← smul_add, osc, sub_add_cancel]
    simp only [h2]
    have hi' : Continuous fun θ => (inner ℝ (osc V j θ) m : ℝ) • loopMean j := hi.smul continuous_const
    rw [mean_add (continuous_cov V hj m) hi', cov_apply V hj]
    have h3 : mean (fun θ => (inner ℝ (osc V j θ) m : ℝ) • loopMean j) = 0 := by
      refine (mean_clm (ContinuousLinearMap.toSpanSingleton ℝ (loopMean j)) hi).trans ?_
      have h4 : mean (fun θ => (inner ℝ (osc V j θ) m : ℝ)) = 0 := by
        simp only [real_inner_comm m]
        rw [mean_inner hw, mean_osc V hj, inner_zero_right]
      rw [h4, map_zero]
    rw [h3, add_zero]
  have h2 : ∀ θ, solW V j ρ θ = (radSq V j)⁻¹ • ((ρ θ • V.V j θ +
      (radSq V j)⁻¹ • ((inner ℝ (osc V j θ) m : ℝ) • V.V j θ)) - m) := by
    intro θ
    rw [solW, add_smul, mul_smul]
  have h3 : solW V j ρ = _ := funext h2
  have h4 : Continuous fun θ => ρ θ • V.V j θ := hρ.smul hV
  have h5 : Continuous fun θ => (radSq V j)⁻¹ • ((inner ℝ (osc V j θ) m : ℝ) • V.V j θ) :=
    cont_const_smul _ (cont_smul hi hV)
  rw [h3, mean_smul, mean_sub_const (cont_add h4 h5), mean_add h4 h5, mean_smul, h1, hm,
    ← solM_eq V hj, sub_self, smul_zero]

theorem inner_loop_solW (hj : j ∈ V.N) (ρ : ℝ → ℝ) (θ : ℝ) : inner ℝ (V.V j θ) (solW V j ρ θ) =
    ρ θ - (radSq V j)⁻¹ * inner ℝ (loopMean j) (solM V j ρ) := by
  have hR : radSq V j ≠ 0 := (V.radius_pos j hj).ne'
  have h1 : ‖V.V j θ‖ ^ 2 = radSq V j := V.norm_sq j hj θ
  rw [solW, real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    h1, osc, inner_sub_left]
  field_simp
  ring

/-- The leading derivative `X = G_x + w` and the loop have the same products with the vectors of the plane. -/
theorem inner_lead_eq {q : E 4} (hq : q ∈ loopPlane j) (θ : ℝ) :
    inner ℝ (j.2 0 + osc V j θ) q = inner ℝ (V.V j θ) q := by
  have h1 : inner ℝ (j.2 0 - loopMean j) q = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero (K := loopPlane j) (j.2 0) q hq |> fun h => by
      rwa [real_inner_comm] at h
  have h2 : j.2 0 + osc V j θ = (j.2 0 - loopMean j) + V.V j θ := by
    rw [osc]
    abel
  rw [h2, inner_add_left, h1, zero_add]

end Solve

end SurfaceEmbedding.Expansion
