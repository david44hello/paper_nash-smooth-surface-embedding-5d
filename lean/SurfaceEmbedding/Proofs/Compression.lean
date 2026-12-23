-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.Compression.Radial
public import SurfaceEmbedding.Proofs.Compression.Blend

@[expose] public section

/-!
# The radial compression near a centre
-/

namespace SurfaceEmbedding

open Set Topology Filter Paper
open scoped ContDiff

namespace Compression

/-- In normal coordinates the metric does not increase under a contraction of the radius, in the directions
across the radius. -/
lemma scaled_form_le {G : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {r C : ℝ} (h0 : G 0 = 1) (hC : 0 ≤ C)
    (h : ∀ x ∈ Metric.closedBall (0 : E 2) r, ∀ y ∈ Metric.closedBall (0 : E 2) r, ∀ v,
      |qf (G x) v - qf (G y) v| ≤ C * ‖x - y‖ * ‖v‖ ^ 2)
    {x : E 2} (hx : ‖x‖ ≤ r) (hxC : C * ‖x‖ ≤ 1 / 4) {m : ℝ} (hm : 0 ≤ m) (hm1 : m ≤ 1) (z : E 2) :
    m ^ 2 * qf (G (m • x)) z ≤ qf (G x) z := by
  have hz : 0 ≤ ‖z‖ ^ 2 := by positivity
  have hmx : ‖m • x‖ ≤ ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg hm]
    exact mul_le_of_le_one_left (norm_nonneg _) hm1
  have hxm : x ∈ Metric.closedBall (0 : E 2) r := mem_closedBall_zero_iff.mpr hx
  have hym : m • x ∈ Metric.closedBall (0 : E 2) r := mem_closedBall_zero_iff.mpr (hmx.trans hx)
  have h0m : (0 : E 2) ∈ Metric.closedBall (0 : E 2) r :=
    Metric.mem_closedBall_self ((norm_nonneg _).trans hx)
  have h1 := (abs_le.mp (h _ hxm _ hym z)).1
  have h2 := (abs_le.mp (h _ hym _ h0m z)).1
  rw [h0, qf_one, sub_zero] at h2
  have h3 : ‖x - m • x‖ = (1 - m) * ‖x‖ := by
    rw [show x - m • x = (1 - m) • x by module, norm_smul, Real.norm_of_nonneg (by linarith)]
  rw [h3] at h1
  have h4 : C * ((1 - m) * ‖x‖) * ‖z‖ ^ 2 ≤ (1 - m) * (1 / 4) * ‖z‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ hz
    calc C * ((1 - m) * ‖x‖) = (1 - m) * (C * ‖x‖) := by ring
      _ ≤ (1 - m) * (1 / 4) := mul_le_mul_of_nonneg_left hxC (by linarith)
  have h5 : C * ‖m • x‖ * ‖z‖ ^ 2 ≤ 1 / 4 * ‖z‖ ^ 2 :=
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hmx hC).trans hxC) hz
  have h6 : 3 / 4 * ‖z‖ ^ 2 ≤ qf (G (m • x)) z := by linarith
  have h7 : 0 ≤ 1 - m ^ 2 := by nlinarith
  have h8 := mul_le_mul_of_nonneg_left h6 h7
  have h9 : 0 ≤ (1 - m) * ‖z‖ ^ 2 := mul_nonneg (by linarith) hz
  have h10 : 0 ≤ m * ((1 - m) * ‖z‖ ^ 2) := mul_nonneg hm h9
  nlinarith

/-- A lower bound for the metric near the centre. -/
lemma form_ge {G : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {r C : ℝ} (h0 : G 0 = 1)
    (h : ∀ x ∈ Metric.closedBall (0 : E 2) r, ∀ y ∈ Metric.closedBall (0 : E 2) r, ∀ v,
      |qf (G x) v - qf (G y) v| ≤ C * ‖x - y‖ * ‖v‖ ^ 2)
    {x : E 2} (hx : ‖x‖ ≤ r) (v : E 2) : (1 - C * ‖x‖) * ‖v‖ ^ 2 ≤ qf (G x) v := by
  have h1 := (abs_le.mp (h x (mem_closedBall_zero_iff.mpr hx) 0
    (Metric.mem_closedBall_self ((norm_nonneg _).trans hx)) v)).1
  rw [h0, qf_one, sub_zero] at h1
  linarith

namespace BlendData

variable {σ b C K : ℝ} {P : E 2 → E 2} {χ : E 2 → ℝ} {f : E 2 → E 4}

/-- The blend is strictly short in the outer ring. -/
lemma short_ring (h : BlendData σ b C K P χ f) {G : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {r : ℝ}
    (h0 : G 0 = 1) (hbr : b ≤ r)
    (hG : ∀ x ∈ Metric.closedBall (0 : E 2) r, ∀ y ∈ Metric.closedBall (0 : E 2) r, ∀ v,
      |qf (G x) v - qf (G y) v| ≤ C * ‖x - y‖ * ‖v‖ ^ 2)
    {x : E 2} (hx : b / 2 ≤ ‖x‖) (hxb : ‖x‖ ≤ b) {v : E 2} (hv : v ≠ 0) :
    ‖fderiv ℝ (blend P χ f) x v‖ ^ 2 < qf (G x) v := by
  have hv2 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv) 2
  have hσ := h.σ_pos
  have hσ1 := h.σ_lt
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (h.norm_fderiv_ring hx v) 2
  rw [mul_pow] at h1
  have h2 := form_ge h0 hG (hxb.trans hbr) v
  have h3 : C * ‖x‖ ≤ (1 - σ) / 4 := (mul_le_mul_of_nonneg_left hxb h.C_nonneg).trans h.C_mul_b_le
  have h4 : (σ + (1 - σ) / 4) ^ 2 < 1 - C * ‖x‖ := by nlinarith
  exact h1.trans_lt ((mul_lt_mul_of_pos_right h4 hv2).trans_le h2)

/-- The blend is strictly short inside, where it is the composition with the contraction. -/
lemma short_inner (h : BlendData σ b C K P χ f) {G : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {r R δ : ℝ}
    (hN : IsNormalMat R G) (hrR : r < R) (hbr : b ≤ r)
    (hG : ∀ x ∈ Metric.closedBall (0 : E 2) r, ∀ y ∈ Metric.closedBall (0 : E 2) r, ∀ v,
      |qf (G x) v - qf (G y) v| ≤ C * ‖x - y‖ * ‖v‖ ^ 2)
    (hδ : 0 < δ) (hδ1 : δ < 1) {x : E 2} (hx0 : x ≠ 0) (hx : ‖x‖ < b / 2)
    (hf : inducedMat f (P x) = (1 - δ) • G (P x)) {v : E 2} (hv : v ≠ 0) :
    ‖fderiv ℝ (blend P χ f) x v‖ ^ 2 < qf (G x) v := by
  have hb := h.b_pos
  have hσ := h.σ_pos
  have hxR : x ∈ Metric.ball (0 : E 2) R := mem_ball_zero_iff.mpr (by linarith)
  have hPR : P x ∈ Metric.ball (0 : E 2) R :=
    mem_ball_zero_iff.mpr ((h.norm_P_le x).trans_lt (by linarith))
  rw [h.fderiv_inner hx, ← qf_inducedMat, hf, qf_smul]
  obtain ⟨m, c, hm, hm1, hc, hc1, hPx, hd⟩ := h.radial x
  have hm0 : 0 < m := hσ.trans_le hm
  have hxC : C * ‖x‖ ≤ 1 / 4 := by
    linarith [mul_le_mul_of_nonneg_left (by linarith : ‖x‖ ≤ b) h.C_nonneg, h.C_mul_b_le]
  have hBx : ∀ i, ∑ j, G (P x) i j * x j = x i := fun i => by
    have h1 := hN.radial _ hPR i
    rw [hPx] at h1 ⊢
    simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two] at h1 ⊢
    exact mul_left_cancel₀ hm0.ne' (by linarith)
  have h2 := qf_compress (symm_of_posDef (hN.posDef x hxR)) (symm_of_posDef (hN.posDef _ hPR)) hx0
    (hN.radial x hxR) hBx hc (by linarith) hm1
    (fun z => by
      rw [hPx]
      exact scaled_form_le hN.center h.C_nonneg hG (by linarith) hxC hm0.le hm1 z) v
  rw [← hd] at h2
  have h3 := qf_pos (hN.posDef x hxR) hv
  calc (1 - δ) * qf (G (P x)) (fderiv ℝ P x v) ≤ (1 - δ) * qf (G x) v :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
    _ < qf (G x) v := by nlinarith

end BlendData

end Compression

open Compression

/-- The radial compression in normal coordinates. -/
theorem compression : Paper.Compression := by
  intro R r σ ρ G I hG hσ hσ1 hr hrR hρ hI hI0 hI1
  have hr' : r / 2 < r := by linarith
  have hrR' : r / 2 < R := by linarith
  have hI1' : fderiv ℝ I 0 = inclL := ContinuousLinearMap.ext hI1
  obtain ⟨CG, hCG, hGb⟩ := exists_form_bound hG hrR'
  obtain ⟨CI, hCI, hIb⟩ := exists_fderiv_bound hr' hI hI1'
  obtain ⟨K, hK, hcut⟩ := exists_cutoff
  set C : ℝ := CG + (CI + 1) with hC
  have hCpos : 0 < C := by linarith
  have hGb' : ∀ x ∈ Metric.closedBall (0 : E 2) (r / 2), ∀ y ∈ Metric.closedBall (0 : E 2) (r / 2),
      ∀ v, |qf (G x) v - qf (G y) v| ≤ C * ‖x - y‖ * ‖v‖ ^ 2 := fun x hx y hy v =>
    (hGb x hx y hy v).trans (by gcongr; linarith)
  set t : ℝ := min (σ / 4) ((1 - σ) / 4) with ht
  have htpos : 0 < t := lt_min (by linarith) (by linarith)
  have hCK : 0 < C * (1 + K) := by positivity
  set b₁ : ℝ := min (r / 2) (min (ρ / 2) (t / (C * (1 + K)))) with hb₁
  have hb₁pos : 0 < b₁ := lt_min (by linarith) (lt_min (by linarith) (by positivity))
  have hb₁r : b₁ ≤ r / 2 := min_le_left _ _
  have hb₁ρ : b₁ ≤ ρ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hsmall : C * (1 + K) * b₁ ≤ t := by
    have h1 : b₁ ≤ t / (C * (1 + K)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ hCK] at h1
    linarith
  obtain ⟨b₀, hb₀, hb₀₁, P, hPs, hPin, hPout, hPge, hPrad⟩ :=
    exists_radial hσ hσ1 (show 0 < b₁ / 4 by linarith)
  obtain ⟨χ, hχs, hχ1, hχ0, hχb, hχd⟩ := hcut b₁ hb₁pos
  refine ⟨b₀, b₁, hb₀, by linarith, by linarith, by linarith, fun δ₀ J hδ₀ hJ hJ0 hJc hJm => ?_⟩
  have h00 : (0 : ℝ) ∈ Ioo (-δ₀) δ₀ := ⟨by linarith, hδ₀⟩
  have hJc' : ∀ δ ∈ Ioo (-δ₀) δ₀, fderiv ℝ (J δ) 0 = inclL := fun δ hδ =>
    ContinuousLinearMap.ext (hJc δ hδ).2
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.mp (eventually_fderiv_close hr' hδ₀ hJ hJc')
  refine ⟨min (min ε δ₀) 1, lt_min (lt_min hε hδ₀) one_pos, fun δ hδ => ?_⟩
  have hδε : δ < ε := hδ.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδδ₀ : δ < δ₀ := hδ.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδ1 : δ < 1 := hδ.2.trans_le (min_le_right _ _)
  have hδm : δ ∈ Ioo (-δ₀) δ₀ := ⟨by linarith [hδ.1], hδδ₀⟩
  have hclose := hεb (show dist δ 0 < ε by rwa [Real.dist_eq, sub_zero, abs_of_pos hδ.1])
  have hsub : Metric.closedBall (0 : E 2) (r / 2) ⊆ Metric.ball 0 r :=
    Metric.closedBall_subset_ball hr'
  have hder : ∀ y ∈ Metric.closedBall (0 : E 2) (r / 2),
      ‖fderiv ℝ (J δ) y - inclL‖ ≤ C * ‖y‖ := by
    intro y hy
    have h1 : J 0 =ᶠ[𝓝 y] I := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (hsub hy)] with x hx using hJ0 x hx
    have h2 := hclose y hy
    rw [h1.fderiv_eq] at h2
    calc ‖fderiv ℝ (J δ) y - inclL‖
        = ‖(fderiv ℝ (J δ) y - fderiv ℝ I y) + (fderiv ℝ I y - inclL)‖ := by congr 1; abel
      _ ≤ ‖y‖ + CI * ‖y‖ := (norm_add_le _ _).trans (add_le_add h2 (hIb y hy))
      _ ≤ C * ‖y‖ := by nlinarith [norm_nonneg y, mul_nonneg hCG (norm_nonneg y)]
  have hsm : ∀ y ∈ Metric.closedBall (0 : E 2) (r / 2), ContDiffAt ℝ ∞ (J δ) y := fun y hy =>
    contDiffAt_slice hJ hδm (hsub hy)
  have hmem : ∀ {y : E 2}, ‖y‖ ≤ b₁ → y ∈ Metric.closedBall (0 : E 2) (r / 2) := fun hy =>
    mem_closedBall_zero_iff.mpr (hy.trans hb₁r)
  have hB : BlendData σ b₁ C K P χ (J δ) :=
    { σ_pos := hσ
      σ_lt := hσ1
      b_pos := hb₁pos
      C_nonneg := hCpos.le
      K_nonneg := hK
      small := hsmall.trans (min_le_left _ _)
      small' := hsmall.trans (min_le_right _ _)
      smooth_P := hPs
      outer := hPout
      radial := hPrad
      smooth_χ := hχs
      one := hχ1
      zero := hχ0
      bound := hχb
      bound_deriv := hχd
      smooth_f := fun x hx => hsm x (hmem hx)
      value := fun x hx => norm_sub_le hCpos.le
        (fun y hy => (hsm y hy).differentiableAt (by simp)) (hJc δ hδm).1 hder (hmem hx)
      deriv := fun x hx => hder x (hmem hx) }
  refine ⟨blend P χ (J δ), hB.contDiff_blend, fun x hx => ?_, fun x hx => ?_, fun x hx hx' => ?_,
    hB.norm_blend_le, fun x v hv => hB.monotone x hv⟩
  · have hx' : ‖x‖ ≤ b₀ := mem_closedBall_zero_iff.mp hx
    simp [blend, hPin x hx', hχ1 x (by linarith)]
  · rw [blend, hχ0 x (by linarith), zero_smul, add_zero, hPout x (by linarith), inclL_apply]
  · have hxR : x ∈ Metric.ball (0 : E 2) R := mem_ball_zero_iff.mpr (by linarith)
    refine posDef_sub (hG.posDef x hxR) fun v hv => ?_
    rcases le_or_gt (b₁ / 2) ‖x‖ with h | h
    · exact hB.short_ring hG.center hb₁r hGb' h hx' hv
    · refine hB.short_inner hG hrR' hb₁r hGb' hδ.1 hδ1 (norm_pos_iff.mp (hb₀.trans_le hx)) h ?_ hv
      exact hJm δ hδm (P x) (mem_ball_zero_iff.mpr ((hB.norm_P_le x).trans_lt (by linarith)))
        (hPge x hx)

end SurfaceEmbedding
