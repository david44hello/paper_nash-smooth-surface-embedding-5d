-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.LocalNegative.Reduced

@[expose] public section

/-!
# Lemma 3.2

With the height `w = s κ x₀ x₁` the metric `b = G - dw²` has curvature `-κ²` at the centre. The Codazzi system
gives a second form for `b`. The frame system gives a surface in `ℝ³` with these forms, and `(f, w)` is the map
into `ℝ⁴`. The files in `LocalNegative/` contain linear equations with parameters (`Volterra`, `Frobenius`), the
compatibility conditions (`Compat`), and the moving frame (`Frame`, `Immersion`, `Family`, `Reduced`).
-/

namespace SurfaceEmbedding

open Set Topology
open scoped ContDiff

open LocalNegative in
/-- Lemma 3.2 from Taylor's theorems. -/
theorem lemma32 (hE : HyperbolicExistence) (hU : HyperbolicUniqueness)
    (hC : HyperbolicContinuation) : Paper.Lemma32 := by
  intro R G₀ s hR hs hG hpos h1 hd hK
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = √(-curvLocal G₀ 0 / 2) := ⟨_, rfl⟩
  have hκ : 0 < κ := hκdef ▸ Real.sqrt_pos.2 (by linarith)
  have hκ2 : κ ^ 2 = -curvLocal G₀ 0 / 2 := by rw [hκdef]; exact Real.sq_sqrt (by linarith)
  rw [← hκdef]
  have hc2 : (s * κ) ^ 2 = κ ^ 2 := by rcases hs with rfl | rfl <;> ring
  obtain ⟨R', hR', hR'R, hb0, hb⟩ := exists_radius (c := s * κ) hR hG hpos h1 (by rw [hc2, hκ2]; linarith)
  have hsub : Metric.ball (0 : E 2) R' ⊆ Metric.ball 0 R := Metric.ball_subset_ball hR'R
  have hKb : curvLocal (grb (s * κ) G₀) 0 = -κ ^ 2 := by rw [hb0, hc2, hκ2]; ring
  obtain ⟨r₁, hr₁, hr₁R, L₀, P₀, hfam⟩ := exists_codazzi_family hE hU hC hR' hκ
    (fun i j => (contDiffOn_grb (c := s * κ) hG i j).mono hsub) (fun x hx => (hb x hx).1)
    (fun x hx => (hb x hx).2)
  have hfam' : ∀ G : ℝ → E 2 → Matrix (Fin 2) (Fin 2) ℝ, Paper.MetricFamily R G₀ G → ∃ δ₀, ∃ L P,
      Fam r₁ κ (grb (s * κ) G₀) L₀ P₀ (fun δ => grb (s * κ) (G δ)) L P δ₀ := fun G hGf =>
    exists_fam hr₁ hr₁R hκ (metricFamily_grb hR'R hGf) (grb_zero h1) (christoffel_grb_zero hR hG hd) hKb
      (hfam _ (metricFamily_grb hR'R hGf))
  obtain ⟨δc, Lc, Pc, Hc⟩ := hfam' _ (metricFamily_const hG hpos)
  obtain ⟨C₀, hC₀⟩ := Hc.exists_bound hr₁
  have hC0 : 0 ≤ C₀ := (formNorm_nonneg _ 0).trans (hC₀ 0 (Metric.mem_closedBall_self (by linarith)))
  obtain ⟨r, hr, hrr₁, hCr⟩ : ∃ r > 0, r ≤ r₁ / 2 ∧ (C₀ + 1) * r ≤ 1 / 8 := by
    refine ⟨min (r₁ / 2) (1 / (8 * (C₀ + 1))), lt_min (by linarith) (by positivity), min_le_left _ _, ?_⟩
    calc (C₀ + 1) * min (r₁ / 2) (1 / (8 * (C₀ + 1))) ≤ (C₀ + 1) * (1 / (8 * (C₀ + 1))) := by
          gcongr
          exact min_le_right _ _
      _ = 1 / 8 := by field_simp
  obtain ⟨δ₂, hδ₂, hδ₂c, Fc, hFc, hFc'⟩ := Hc.exists_solution hC₀ hr hrr₁ hCr
  have hz₂ : (0 : ℝ) ∈ Ioo (-δ₂) δ₂ := ⟨by linarith, hδ₂⟩
  obtain ⟨hI1, hI2, hI3, hI4⟩ := (surf_spec Hc hr (by linarith) hδ₂c hFc hFc').2 0 hz₂
  refine ⟨r, hr, by linarith, surf (Fc 0) (s * κ), hI1, hI2, hI3, hI4, fun G hGf => ?_⟩
  obtain ⟨δ₀, L, P, H⟩ := hfam' G hGf
  obtain ⟨δ₁, hδ₁, hδ₁₀, F, hF, hF'⟩ := H.exists_solution hC₀ hr hrr₁ hCr
  have hz₁ : (0 : ℝ) ∈ Ioo (-δ₁) δ₁ := ⟨by linarith, hδ₁⟩
  obtain ⟨hJ1, hJ2⟩ := surf_spec H hr (by linarith) hδ₁₀ hF hF'
  have hin : Metric.ball (0 : E 2) r ⊆ Metric.closedBall 0 (r₁ / 2) :=
    (Metric.ball_subset_ball hrr₁).trans Metric.ball_subset_closedBall
  have hin' : Metric.ball (0 : E 2) r ⊆ Metric.ball 0 r₁ := Metric.ball_subset_ball (by linarith)
  have hF0 : ∀ x ∈ Metric.ball (0 : E 2) r, F 0 x = Fc 0 x :=
    frame_unique (K := C₀) (fun x hx => ((hF' 0 hz₁).2 x hx).1) (fun x hx => ((hFc' 0 hz₂).2 x hx).1)
      (fun x hx i => (H.start (hin' hx) i).trans (Hc.start (hin' hx) i).symm)
      (fun x hx => (H.formNorm_cf (hin' hx)).trans_le (hC₀ x (hin hx)))
      ((hF' 0 hz₁).1.trans (hFc' 0 hz₂).1.symm)
  refine ⟨δ₁, hδ₁, fun δ => surf (F δ) (s * κ), hJ1, fun x hx => surf_congr (hF0 x hx),
    fun δ hδ => (hJ2 δ hδ).2⟩

end SurfaceEmbedding
