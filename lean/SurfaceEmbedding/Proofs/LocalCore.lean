-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.LocalCore.Verify
public import SurfaceEmbedding.Proofs.Isotopy

@[expose] public section

/-!
# The change of the map near one centre with negative curvature

In normal coordinates the map is first made linear near the centre. Then it is replaced by the map of
Lemma 3.2 with a prescribed deficit, composed with a radial compression. Both changes are small and keep the
lift embedded.
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

open LocalCore in
/-- The change of the map at one centre, from the results on normal coordinates, on the linear patch, on the
compression, on the angular tests and on the fixed disks. -/
theorem localCore (hnc : NormalCoordinates.{u}) (hcur : CurvatureInvariance.{u})
    (htra : SecondFormTransfer.{u}) (hmono : MonotoneModification.{u}) (hpatch : LinearPatch.{u})
    (h32 : Lemma32) (hcomp : Compression) (hang : AngularTests) (hdisk : AnnulusDisks.{u}) :
    LocalCore.{u} := by
  intro M _ _ _ _ _ _ g F k u s p W hu hF hW hpW hshort hK hs ε hε
  obtain ⟨φ, R₀, hφ₀⟩ := hnc M g p
  obtain ⟨R, hR, hφ, hRW⟩ := exists_shrink hφ₀ hW hpW
  obtain ⟨F₁, σ, r, A, hσ, hσ1, hr, hrR, hdet, hF₁, hiso₁, hd₁, hoff₁, hsh₁, hlin⟩ :=
    hpatch M g F k u φ p R hu hF hφ
      (fun q hq => hshort q (hRW (image_mono Metric.ball_subset_closedBall hq))) (ε / 2) (half_pos hε)
  have hsub : Metric.closedBall (0 : E 2) r ⊆ φ.target :=
    (Metric.closedBall_subset_closedBall hrR.le).trans hφ.closedBall_subset
  have hread₁ : Reads φ F₁ (F p) A (fun x => incl (σ • x)) r :=
    ⟨hφ.mem, hF₁.1.1, contDiff_scaled σ, Metric.ball_subset_closedBall.trans hsub,
      fun x hx => hlin x (Metric.ball_subset_closedBall hx)⟩
  obtain ⟨ε₁, hε₁, hmon⟩ := hmono M F₁ k u φ (frameProj A) r (r / 2) hu hF₁ hφ.mem (half_pos hr)
    (half_lt_self hr) hsub (hread₁.pos (scaled_pos hσ))
  obtain ⟨κ, θ, a, b₀, b₁, r₀, r₁, δ, N, d, b, ψ, U, Φ, hbR, hbρ, hP⟩ :=
    exists_planeData h32 hcomp hang hdisk hφ ((curvLocal_center hcur hφ).trans_lt hK) hs hσ hσ1
      (ρ := min (r / 2) (min (ε₁ / 8) (ε / 8))) (by positivity)
  have hb₁ : b₁ < r / 2 := hbρ.trans_le (min_le_left _ _)
  have hb₂ : b₁ < ε₁ / 8 := hbρ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hb₃ : b₁ < ε / 8 := hbρ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hb₀ : 0 < b₁ := (hP.ring.pos.trans (hP.ring.lt.trans hP.ring.lt_a)).trans
    (hP.a_le.trans_lt hP.lt)
  have hbr : b₁ < r := by linarith
  obtain ⟨F', hread, hoff, hdist⟩ := exists_change hσ hσ1 hread₁ hsub hb₀ hbr hP.tests.smooth hP.linear
    hP.norm_le
  obtain ⟨hemb, hiso⟩ := hmon F' hread.smooth
    (fun q hq => hoff q fun h => hq (image_mono (Metric.closedBall_subset_closedBall hb₁.le) h))
    (fun q => (hdist q).trans_lt (by linarith)) (hread.pos hP.pos)
  have hcl : ∀ {t : ℝ}, t ≤ R → IsClosed (φ.symm '' Metric.closedBall (0 : E 2) t) := fun ht =>
    (isCompact_ball_image ((Metric.closedBall_subset_closedBall ht).trans
      hφ.closedBall_subset)).isClosed
  have hsh : ∀ q ∈ W, q ∉ φ.symm '' Metric.closedBall 0 b₁ → ∀ v : TangentSpace (𝓡 2) q, v ≠ 0 →
      gam F' q v v < g.inner q v v := by
    intro q hqW hq v hv
    have h1 : F' =ᶠ[𝓝 q] F₁ := by
      filter_upwards [(hcl hbR.le).isOpen_compl.mem_nhds hq] with z hz using hoff z hz
    rw [CoreAssembly.gam_congr h1]
    by_cases hqR : q ∈ φ.symm '' Metric.ball 0 R
    · exact hsh₁ q hqR v hv
    · have h2 : F₁ =ᶠ[𝓝 q] F := by
        filter_upwards [(hcl (half_le_self hR.le)).isOpen_compl.mem_nhds fun h => hqR (image_mono
          (Metric.closedBall_subset_ball (half_lt_self hR)) h)] with z hz using hoff₁ z hz
      rw [CoreAssembly.gam_congr h2]
      exact hshort q hqW v hv
  obtain ⟨D, hD⟩ := hP.coreAt hread hbr htra hφ hRW hbR hdet hsh
  refine ⟨F', hemb, hiso₁.trans hiso, fun q => ?_, ⟨φ.symm '' Metric.closedBall 0 R, hRW, hcl le_rfl,
    fun q hq => ?_⟩, D, N, d, _, ψ, _, U, _, _, hD⟩
  · linarith [dist_triangle (F' q) (F₁ q) (F q), hdist q, hd₁ q]
  · rw [hoff q fun h => hq (image_mono (Metric.closedBall_subset_closedBall hbR.le) h),
      hoff₁ q fun h => hq (image_mono (Metric.closedBall_subset_closedBall (half_le_self hR.le)) h)]

end SurfaceEmbedding
