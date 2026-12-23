-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.LoopConstruction.Build

@[expose] public section

/-!
# The cross term at the turns

The derivative of the loop with respect to the angle is orthogonal to `X`, `Y` and `G_yy`. So a large
`y`-derivative of the angle gives a large cross term where the loop is stationary in the phase.
-/

namespace SurfaceEmbedding.LoopConstruction

open Set Topology Filter Manifold
open scoped ContDiff Manifold Real

section Flow

variable {ν : E 2 → E 4} {G : E 2 → E 4} {α : E 2 → ℝ} {𝒱 : Par → ℝ → ℂ} {O : Set (E 2)} {x : E 2}
  {s θ : ℝ}

/-- The part of the leading derivative that does not depend on the loop. -/
noncomputable def slow (G : E 2 → E 4) (x : E 2) : E 4 := pdv 0 G x - loopMean (posJet G x)

theorem contDiffAt_slow (hG : ContDiffAt ℝ ∞ G x)
    (hg : gram2 (pdv 1 G x) (pdv 1 (pdv 1 G) x) ≠ 0) : ContDiffAt ℝ ∞ (slow G) x :=
  (contDiffAt_pdv hG 0).sub
    (ContDiffAt.comp (g := loopMean) x (contDiffAt_loopMean (j := posJet G x) hg) (contDiffAt_posJet hG))

theorem inner_slow {w : E 4} (hw : w ∈ loopPlane (posJet G x)) : inner ℝ (slow G x) w = 0 :=
  Submodule.inner_left_of_mem_orthogonal hw (Submodule.sub_starProjection_mem_orthogonal _)

theorem flow_mem_plane (hj : posJet G x ∈ frameSet O ν) :
    flow 𝒱 G α ν (x, s, θ) ∈ loopPlane (posJet G x) := emb_mem_plane hj _

/-- The derivative with respect to the angle is orthogonal to the slow vectors and to the loop. -/
theorem flow_angle_orthogonal (h𝒱 : IsLoopFamily 𝒱) (hO : IsOpen O) (hν : ContDiffOn ℝ ∞ ν O)
    (hG : ContDiffAt ℝ ∞ G x) (hα : ContDiffAt ℝ ∞ α x) (hj : posJet G x ∈ frameSet O ν)
    (hα0 : α x ≠ 0) :
    fderiv ℝ (flow 𝒱 G α ν) (x, s, θ) (0, 1, 0) ∈ (Submodule.span ℝ
      {slow G x + flow 𝒱 G α ν (x, s, θ), pdv 1 G x, pdv 1 (pdv 1 G) x})ᗮ := by
  have hp : ∀ r, (zet ν (posJet G x), α x, r) ∈ dom := fun r => mem_dom_of_pos hα0 r
  have hd : DifferentiableAt ℝ (flow 𝒱 G α ν) (x, s, θ) :=
    (contDiffAt_flow h𝒱 hO hν (q := (x, s, θ)) hG hα hj (hp s)).differentiableAt (by simp)
  have h1 := hasDerivAt_angle_var hd
  have e2 := h1.unique (hasDerivAt_emb (ax₁ ν (posJet G x)) (ax₂ ν (posJet G x))
    (h𝒱.hasDerivAt_angle (hp s) θ))
  have hw : fderiv ℝ (flow 𝒱 G α ν) (x, s, θ) (0, 1, 0) ∈ loopPlane (posJet G x) := by
    rw [e2]
    exact emb_mem_plane hj _
  obtain ⟨h2, h3⟩ := mem_span_pair_orthogonal.1 hw
  have h4 : inner ℝ (flow 𝒱 G α ν (x, s, θ)) (fderiv ℝ (flow 𝒱 G α ν) (x, s, θ) (0, 1, 0)) = (0 : ℝ) := by
    have h5 := h1.norm_sq
    have h6 : (fun r => ‖flow 𝒱 G α ν (x, r, θ)‖ ^ 2) =
        fun _ => ‖flow 𝒱 G α ν (x, s, θ)‖ ^ 2 := by
      funext r
      congr 1
      refine (norm_emb_frame hj _).trans (Eq.trans ?_ (norm_emb_frame hj _).symm)
      exact (h𝒱.norm_eq _ (hp r) θ).trans (h𝒱.norm_eq _ (hp s) θ).symm
    rw [h6] at h5
    have h7 := h5.unique (hasDerivAt_const s _)
    linarith
  rw [Submodule.mem_orthogonal]
  intro v hv
  obtain ⟨b, c, k, rfl⟩ := Submodule.mem_span_triple.1 hv
  have h2' : inner ℝ (pdv 1 G x) (fderiv ℝ (flow 𝒱 G α ν) (x, s, θ) (0, 1, 0)) = (0 : ℝ) := h2
  have h3' : inner ℝ (pdv 1 (pdv 1 G) x) (fderiv ℝ (flow 𝒱 G α ν) (x, s, θ) (0, 1, 0)) = (0 : ℝ) := h3
  simp only [inner_add_left, real_inner_smul_left, inner_slow hw, h4, h2', h3']
  ring

end Flow

section Loop

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {F : M → E 4} {d : CoordDisk M}
  {a : M → ℝ} {O : Set (E 2)} {ν : E 2 → E 4} {h : E 2 → ℝ} {𝒱 : Par → ℝ → ℂ}

theorem lead_mkLoop (h𝒱 : IsLoopFamily 𝒱) (D : LoopData F d a O ν h) (x : E 2) (θ : ℝ) :
    (mkLoop h𝒱 D).lead x θ = slow (d.read F) x + flow 𝒱 (d.read F) (amp d a) ν (x, h x, θ) := rfl

theorem along_mkLoop (h𝒱 : IsLoopFamily 𝒱) (D : LoopData F d a O ν h) (x : E 2) (θ : ℝ) :
    (mkLoop h𝒱 D).along x θ = flow 𝒱 (d.read F) (amp d a) ν (x, h x, θ) := rfl

/-- The lower bound for the cross term at a stationary phase. -/
theorem le_mixedCross (h𝒱 : IsLoopFamily 𝒱) (D : LoopData F d a O ν h) {x : E 2} {θ : ℝ}
    (hG : ContDiffAt ℝ ∞ (d.read F) x) (hα : ContDiffAt ℝ ∞ (amp d a) x)
    (hj : posJet (d.read F) x ∈ frameSet O ν) (hα0 : amp d a x ≠ 0) {C C' δ B : ℝ} (hB : 0 ≤ B)
    (hh : pd 1 h x = B) (hC' : ‖pdv 1 (slow (d.read F)) x‖ ≤ C')
    (hC : ‖fderiv ℝ (flow 𝒱 (d.read F) (amp d a) ν) (x, h x, θ) (e 1, 0, 0)‖ ≤ C)
    (hδ : fderiv ℝ (flow 𝒱 (d.read F) (amp d a) ν) (x, h x, θ) (0, 0, 1) = 0 →
      δ ≤ ‖fderiv ℝ (flow 𝒱 (d.read F) (amp d a) ν) (x, h x, θ) (0, 1, 0)‖)
    (hturn : deriv ((mkLoop h𝒱 D).along x) θ = 0) :
    B * δ - (C' + C) ≤ (mkLoop h𝒱 D).mixedCross x θ := by
  set Φ := flow 𝒱 (d.read F) (amp d a) ν with hΦ
  have hp : (zet ν (posJet (d.read F) x), amp d a x, h x) ∈ dom := mem_dom_of_pos hα0 _
  have hd : DifferentiableAt ℝ Φ (x, h x, θ) :=
    (contDiffAt_flow h𝒱 D.isOpen D.smooth_ν (q := (x, h x, θ)) hG hα hj hp).differentiableAt (by simp)
  have h0 : fderiv ℝ Φ (x, h x, θ) (0, 0, 1) = 0 := (hasDerivAt_phase_var hd).deriv.symm.trans hturn
  have hh' : DifferentiableAt ℝ h x := (D.smooth_h.differentiable (by simp)) x
  have hs : DifferentiableAt ℝ (slow (d.read F)) x :=
    (contDiffAt_slow hG (show gram2 (pdv 1 (d.read F) x) (pdv 1 (pdv 1 (d.read F)) x) ≠ 0 from
      hj.2.1.ne')).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (fun y => Φ (y, h y, θ)) x :=
    DifferentiableAt.comp (g := Φ) (f := fun y => ((y, h y, θ) : E 2 × ℝ × ℝ)) x hd
      (differentiableAt_id.prodMk (hh'.prodMk (differentiableAt_const θ)))
  have h1 : (mkLoop h𝒱 D).leadY x θ = pdv 1 (slow (d.read F)) x +
      (fderiv ℝ Φ (x, h x, θ) (e 1, 0, 0) + B • fderiv ℝ Φ (x, h x, θ) (0, 1, 0)) := by
    rw [← hh, ← pdv_comp_angle hd hh' 1]
    change fderiv ℝ (fun y => slow (d.read F) y + Φ (y, h y, θ)) x (e 1) = _
    rw [fderiv_fun_add hs hd']
    rfl
  have h2 := flow_angle_orthogonal (s := h x) (θ := θ) h𝒱 D.isOpen D.smooth_ν hG hα hj hα0
  rw [VelocityLoop.mixedCross, h1]
  let P : Submodule ℝ (E 4) := (Submodule.span ℝ {slow (d.read F) x + Φ (x, h x, θ),
    pdv 1 (d.read F) x, pdv 1 (pdv 1 (d.read F)) x})ᗮ
  change B * δ - (C' + C) ≤ ‖P.starProjection (pdv 1 (slow (d.read F)) x +
    (fderiv ℝ Φ (x, h x, θ) (e 1, 0, 0) + B • fderiv ℝ Φ (x, h x, θ) (0, 1, 0)))‖
  have h3 : P.starProjection (fderiv ℝ Φ (x, h x, θ) (0, 1, 0)) =
      fderiv ℝ Φ (x, h x, θ) (0, 1, 0) := Submodule.starProjection_eq_self_iff.2 h2
  have h4 : ∀ v, ‖P.starProjection v‖ ≤ ‖v‖ := fun v => P.norm_starProjection_apply_le v
  have h5 : P.starProjection (pdv 1 (slow (d.read F)) x + (fderiv ℝ Φ (x, h x, θ) (e 1, 0, 0) +
      B • fderiv ℝ Φ (x, h x, θ) (0, 1, 0))) = B • fderiv ℝ Φ (x, h x, θ) (0, 1, 0) +
        (P.starProjection (pdv 1 (slow (d.read F)) x) +
          P.starProjection (fderiv ℝ Φ (x, h x, θ) (e 1, 0, 0))) := by
    rw [map_add, map_add, map_smul, h3]
    abel
  rw [h5]
  have h6 := norm_sub_le_norm_add (B • fderiv ℝ Φ (x, h x, θ) (0, 1, 0))
    (P.starProjection (pdv 1 (slow (d.read F)) x) +
      P.starProjection (fderiv ℝ Φ (x, h x, θ) (e 1, 0, 0)))
  have h7 := (norm_add_le (P.starProjection (pdv 1 (slow (d.read F)) x))
    (P.starProjection (fderiv ℝ Φ (x, h x, θ) (e 1, 0, 0)))).trans
      (add_le_add ((h4 _).trans hC') ((h4 _).trans hC))
  have h8 : B * δ ≤ ‖B • fderiv ℝ Φ (x, h x, θ) (0, 1, 0)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hB]
    exact mul_le_mul_of_nonneg_left (hδ h0) hB
  linarith

end Loop

end SurfaceEmbedding.LoopConstruction
