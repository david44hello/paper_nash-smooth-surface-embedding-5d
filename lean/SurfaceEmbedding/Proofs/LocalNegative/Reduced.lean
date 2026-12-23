-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CodazziSystem
public import SurfaceEmbedding.Proofs.LocalNegative.Family

@[expose] public section

/-!
# The reduced metric `G - dw²` and the map into `ℝ⁴`
-/

namespace SurfaceEmbedding.LocalNegative

open Set Topology
open scoped ContDiff

section Reduced

variable {R c : ℝ} {G₀ : E 2 → Matrix (Fin 2) (Fin 2) ℝ}

/-- The metric `G - dw²` for the height `w = c x₀ x₁`. -/
noncomputable def grb (c : ℝ) (G : E 2 → Matrix (Fin 2) (Fin 2) ℝ) : E 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  Residual.resid G fun _ : Fin 1 => wf c

lemma grb_apply (G : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (x : E 2) (i j : Fin 2) :
    grb c G x i j = G x i j - pd i (wf c) x * pd j (wf c) x := by
  simp [grb, Residual.resid]

lemma grb_zero (h1 : G₀ 0 = 1) : grb c G₀ 0 = 1 := by
  ext i j
  rw [grb_apply, pd_wf_zero, h1, zero_mul, sub_zero]

lemma grb_congr {G : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {x : E 2} (h : G x = G₀ x) :
    grb c G x = grb c G₀ x := by
  ext i j
  rw [grb_apply, grb_apply, h]

lemma contDiffOn_grb (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G₀ x i j) (Metric.ball 0 R)) (i j : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => grb c G₀ x i j) (Metric.ball 0 R) :=
  Residual.contDiffOn_resid Metric.isOpen_ball hG (fun _ => (contDiff_wf c).contDiffOn) i j

lemma grb_transpose {G : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {x : E 2} (h : (G x).transpose = G x) :
    (grb c G x).transpose = grb c G x := by
  ext i j
  rw [Matrix.transpose_apply, grb_apply, grb_apply, ← congrFun (congrFun h i) j, Matrix.transpose_apply,
    mul_comm]

lemma christoffel_grb_zero (hR : 0 < R)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G₀ x i j) (Metric.ball 0 R))
    (hd : ∀ i j, fderiv ℝ (fun x => G₀ x i j) 0 = 0) (k i j : Fin 2) :
    christoffel (grb c G₀) k i j 0 = 0 := by
  have h1 : (fun l => Residual.lowered (grb c G₀) l i j 0) = 0 := by
    funext l
    rw [grb, Residual.lowered_resid Metric.isOpen_ball hG (fun _ => (contDiff_wf c).contDiffOn)
      (Metric.mem_ball_self hR), show Residual.lowered G₀ l i j 0 = 0 by simp [Residual.lowered, pd, hd]]
    simp [pd_wf_zero]
  rw [Residual.christoffel_eq, h1, Matrix.mulVec_zero]
  rfl

/-- The curvature of the reduced metric at the centre. -/
lemma curvLocal_grb_zero (hR : 0 < R)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G₀ x i j) (Metric.ball 0 R))
    (hpos : ∀ x ∈ Metric.ball (0 : E 2) R, (G₀ x).PosDef)
    (hpos' : ∀ x ∈ Metric.ball (0 : E 2) R, (grb c G₀ x).PosDef) (h1 : G₀ 0 = 1) :
    curvLocal (grb c G₀) 0 = curvLocal G₀ 0 + c ^ 2 := by
  have hJ : Residual.jac (fun _ : Fin 1 => wf c) 0 = 0 := by
    ext α i
    exact pd_wf_zero c i
  have h2 := Residual.curvLocal_resid Metric.isOpen_ball hG (w := fun _ : Fin 1 => wf c)
    (fun _ => (contDiff_wf c).contDiffOn) hpos hpos' (Metric.mem_ball_self hR)
    (fun i j _ => pd i (pd j (wf c)) 0) (fun i j => by rw [hJ, Matrix.zero_mulVec, sub_zero])
  obtain ⟨w00, w01, -, w11⟩ := pd_pd_wf c 0
  have h3 : (Residual.resid G₀ (fun _ : Fin 1 => wf c) 0).det = 1 := by
    rw [show Residual.resid G₀ (fun _ : Fin 1 => wf c) 0 = 1 from grb_zero h1, Matrix.det_one]
  rw [hJ, h3, h1] at h2
  simp only [w00, w01, w11] at h2
  simp [Matrix.mulVec, dotProduct] at h2
  rw [grb, h2]
  ring

/-- The reduced metric is positive with negative curvature near the centre. -/
lemma exists_radius (hR : 0 < R) (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G₀ x i j) (Metric.ball 0 R))
    (hpos : ∀ x ∈ Metric.ball (0 : E 2) R, (G₀ x).PosDef) (h1 : G₀ 0 = 1)
    (hK : curvLocal G₀ 0 + c ^ 2 < 0) :
    ∃ R' > 0, R' ≤ R ∧ curvLocal (grb c G₀) 0 = curvLocal G₀ 0 + c ^ 2 ∧
      ∀ x ∈ Metric.ball (0 : E 2) R', (grb c G₀ x).PosDef ∧ curvLocal (grb c G₀) x < 0 := by
  have hb := contDiffOn_grb (c := c) hG
  have hc : ∀ i j, ContinuousAt (fun x => grb c G₀ x i j) 0 := fun i j =>
    (hb i j).continuousOn.continuousAt (Metric.ball_mem_nhds 0 hR)
  have hdc : ContinuousAt (fun x => (grb c G₀ x).det) 0 := by
    simp only [Matrix.det_fin_two]
    exact ((hc 0 0).mul (hc 1 1)).sub ((hc 0 1).mul (hc 1 0))
  have h2 : ∀ᶠ x in 𝓝 (0 : E 2), 0 < grb c G₀ x 0 0 :=
    continuousAt_const.eventually_lt (hc 0 0) (by simp [grb_zero h1])
  have h3 : ∀ᶠ x in 𝓝 (0 : E 2), 0 < (grb c G₀ x).det :=
    continuousAt_const.eventually_lt hdc (by simp [grb_zero h1])
  obtain ⟨R₁, hR₁, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((h2.and h3).and (Metric.ball_mem_nhds (0 : E 2) hR))
  have hsub : Metric.ball (0 : E 2) R₁ ⊆ Metric.ball 0 R := fun x hx => (hball x hx).2
  have hp : ∀ x ∈ Metric.ball (0 : E 2) R₁, (grb c G₀ x).PosDef := fun x hx =>
    CodazziSystem.posDef_of_pos (grb_transpose (Residual.transpose_of_posDef (hpos x (hsub hx))))
      (hball x hx).1.1 (hball x hx).1.2
  have h4 := curvLocal_grb_zero hR₁ (fun i j => (hG i j).mono hsub) (fun x hx => hpos x (hsub hx)) hp h1
  have h5 : ContinuousAt (curvLocal (grb c G₀)) 0 :=
    (contDiffOn_curvLocal Metric.isOpen_ball (fun i j => (hb i j).mono hsub)
      fun x hx => (hp x hx).det_pos.ne').continuousOn.continuousAt (Metric.ball_mem_nhds 0 hR₁)
  have h6 : ∀ᶠ x in 𝓝 (0 : E 2), curvLocal (grb c G₀) x < 0 :=
    h5.eventually_lt continuousAt_const (by rw [h4]; exact hK)
  obtain ⟨R₂, hR₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.1 h6
  refine ⟨min (min R₁ R₂) R, lt_min (lt_min hR₁ hR₂) hR, min_le_right _ _, h4, fun x hx => ⟨hp x ?_, ?_⟩⟩
  · exact Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx
  · exact hball₂ x (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx)

lemma metricFamily_grb {R' : ℝ} (hR' : R' ≤ R) {G : ℝ → E 2 → Matrix (Fin 2) (Fin 2) ℝ}
    (h : Paper.MetricFamily R G₀ G) : Paper.MetricFamily R' (grb c G₀) fun δ => grb c (G δ) := by
  have hsub : Metric.ball (0 : E 2) R' ⊆ Metric.ball 0 R := Metric.ball_subset_ball hR'
  refine ⟨fun i j => ?_, fun δ x hx => grb_transpose (h.symm δ x (hsub hx)),
    fun x hx => grb_congr (h.start x (hsub hx)), ?_⟩
  · have h1 : Joint univ (Metric.ball 0 R') fun δ x => G δ x i j :=
      Joint.mono (h.smooth i j) Subset.rfl hsub
    have h2 : ContDiffOn ℝ ∞ (fun x => pd i (wf c) x * pd j (wf c) x) (Metric.ball 0 R') :=
      (Residual.contDiffOn_pd Metric.isOpen_ball (contDiff_wf c).contDiffOn i).mul
        (Residual.contDiffOn_pd Metric.isOpen_ball (contDiff_wf c).contDiffOn j)
    exact (h1.sub (Joint.of_const h2)).congr fun δ _ x _ => grb_apply (G δ) x i j
  · obtain ⟨ρ, hρ, hc⟩ := h.center
    exact ⟨ρ, hρ, fun δ x hx => grb_congr (hc δ x hx)⟩

lemma metricFamily_const (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G₀ x i j) (Metric.ball 0 R))
    (hpos : ∀ x ∈ Metric.ball (0 : E 2) R, (G₀ x).PosDef) : Paper.MetricFamily R G₀ fun _ => G₀ :=
  ⟨fun i j => Joint.of_const (hG i j), fun _ x hx => Residual.transpose_of_posDef (hpos x hx),
    fun _ _ => rfl, 1, one_pos, fun _ _ _ => rfl⟩

end Reduced

/-- The Codazzi system gives a family of forms. -/
lemma exists_fam {R' r₁ κ : ℝ} {b₀ : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {L₀ P₀ : E 2 → ℝ}
    {b : ℝ → E 2 → Matrix (Fin 2) (Fin 2) ℝ} (hr₁ : 0 < r₁) (hr₁R : r₁ < R') (hκ : 0 < κ)
    (hb : Paper.MetricFamily R' b₀ b) (h0 : b₀ 0 = 1) (hΓ : ∀ k i j, christoffel b₀ k i j 0 = 0)
    (hK : curvLocal b₀ 0 = -κ ^ 2)
    (h : ∃ δ₀ > 0, ∃ L P : ℝ → E 2 → ℝ,
      ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => L q.1 q.2) (Ioo (-δ₀) δ₀ ×ˢ Metric.ball 0 r₁) ∧
      ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => P q.1 q.2) (Ioo (-δ₀) δ₀ ×ˢ Metric.ball 0 r₁) ∧
      (∀ x ∈ Metric.ball (0 : E 2) r₁, L 0 x = L₀ x ∧ P 0 x = P₀ x) ∧
      ∀ δ ∈ Ioo (-δ₀) δ₀, ∀ x ∈ Metric.ball (0 : E 2) r₁, (b δ x).PosDef ∧ 0 < L δ x ∧
        (x 1 = 0 → L δ x = κ ∧ P δ x = 0) ∧
        CodazziAt (b δ) (L δ) (P δ)
          (fun y => (P δ y ^ 2 + curvLocal (b δ) y * (b δ y).det) / L δ y) x) :
    ∃ δ₀, ∃ L P : ℝ → E 2 → ℝ, Fam r₁ κ b₀ L₀ P₀ b L P δ₀ := by
  obtain ⟨δ₀, hδ₀, L, P, hL, hP, hst, hall⟩ := h
  obtain ⟨ρ, hρ, hc⟩ := hb.center
  have hz := Metric.mem_ball_self (x := (0 : E 2)) hr₁
  have hzρ := Metric.mem_ball_self (x := (0 : E 2)) hρ
  have hb0 : ∀ δ, b δ 0 = 1 := fun δ => (hc δ 0 hzρ).trans h0
  refine ⟨δ₀, L, P, ⟨hδ₀, fun i j => ?_, hL, hP, fun x hx => hb.start x (Metric.ball_subset_ball hr₁R.le hx),
    fun x hx => (hst x hx).1, fun x hx => (hst x hx).2, fun δ hδ x hx => (hall δ hδ x hx).1,
    fun δ hδ x hx => (hall δ hδ x hx).2.1, fun δ hδ x hx => (hall δ hδ x hx).2.2.2,
    fun δ _ => hb0 δ, fun δ _ k i j => ?_, fun δ hδ => ?_⟩⟩
  · exact Joint.mono (hb.smooth i j) (subset_univ _) (Metric.ball_subset_ball hr₁R.le)
  · exact (Residual.christoffel_congr Metric.isOpen_ball hzρ (hc δ) k i j).trans (hΓ k i j)
  · obtain ⟨h1, h2⟩ := (hall δ hδ 0 hz).2.2.1 rfl
    refine ⟨h1, h2, ?_⟩
    rw [third, h1, h2, Residual.curvLocal_congr Metric.isOpen_ball hzρ (hc δ), hK, hb0, Matrix.det_one]
    field_simp
    ring

/-- The map into `ℝ⁴` for a family of forms has the required properties. -/
lemma surf_spec {r₁ κ δ₀ δ₁ r s : ℝ} {b₀ : E 2 → Matrix (Fin 2) (Fin 2) ℝ} {L₀ P₀ : E 2 → ℝ}
    {G : ℝ → E 2 → Matrix (Fin 2) (Fin 2) ℝ} {L P : ℝ → E 2 → ℝ}
    (H : Fam r₁ κ b₀ L₀ P₀ (fun δ => grb (s * κ) (G δ)) L P δ₀) (hr : 0 < r) (hr₁ : r < r₁) (hδ : δ₁ ≤ δ₀)
    {F : ℝ → E 2 → Fr}
    (hF : ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => F q.1 q.2) (Ioo (-δ₁) δ₁ ×ˢ Metric.ball 0 r))
    (hF' : ∀ δ ∈ Ioo (-δ₁) δ₁, F δ 0 = fr₀ ∧ ∀ x ∈ Metric.ball (0 : E 2) r,
      FrameAt (fun i => Fam.cf (fun δ => grb (s * κ) (G δ)) L P i δ) (F δ) x ∧ ‖F δ x - fr₀‖ ≤ 1 / 4) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => surf (F q.1) (s * κ) q.2) (Ioo (-δ₁) δ₁ ×ˢ Metric.ball 0 r) ∧
      ∀ δ ∈ Ioo (-δ₁) δ₁, ContDiffOn ℝ ∞ (surf (F δ) (s * κ)) (Metric.ball 0 r) ∧
        InjOn (surf (F δ) (s * κ)) (Metric.ball 0 r) ∧
        (∀ x ∈ Metric.ball (0 : E 2) r, inducedMat (surf (F δ) (s * κ)) x = G δ x) ∧
        Paper.CenterJet κ s (surf (F δ) (s * κ)) := by
  have hsm : ContDiffOn ℝ ∞ (fun q : ℝ × E 2 => surf (F q.1) (s * κ) q.2)
      (Ioo (-δ₁) δ₁ ×ˢ Metric.ball 0 r) :=
    iota.contDiff.comp_contDiffOn
      (hF.fst.prodMk ((contDiff_wf (s * κ)).comp_contDiffOn contDiffOn_snd))
  refine ⟨hsm, fun δ hδ₁ => ?_⟩
  have hδ₀ : δ ∈ Ioo (-δ₀) δ₀ := Ioo_subset_Ioo (neg_le_neg hδ) hδ hδ₁
  obtain ⟨h0, h1⟩ := hF' δ hδ₁
  have h2 : ContDiffOn ℝ ∞ (surf (F δ) (s * κ)) (Metric.ball 0 r) :=
    ContDiffOn.comp (g := fun q : ℝ × E 2 => surf (F q.1) (s * κ) q.2) (f := fun x : E 2 => (δ, x)) hsm
      (by fun_prop) fun _ hx => ⟨hδ₁, hx⟩
  refine ⟨h2, injOn_surf (fun x hx => (h1 x hx).1) fun x hx => (h1 x hx).2, fun x hx => ?_,
    H.centerJet hδ₀ hr h0 (fun x hx => (h1 x hx).1) (h2.contDiffAt (Metric.ball_mem_nhds 0 hr))⟩
  ext i j
  rw [inducedMat_surf (h1 x hx).1, H.gram hδ₀ hr₁ h0 (fun x hx => (h1 x hx).1) hx, grb_apply, sub_add_cancel]

end SurfaceEmbedding.LocalNegative
