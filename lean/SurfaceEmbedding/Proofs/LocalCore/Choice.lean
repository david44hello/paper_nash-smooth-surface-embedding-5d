-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.LocalCore.Normal
public import SurfaceEmbedding.Proofs.LocalCore.Family
public import SurfaceEmbedding.Proofs.LocalCore.Frame

@[expose] public section

/-!
# The choice of the radii, the disks and the parameter

First the disk of Lemma 3.2 gives the angle and the radii. They are chosen before the disks and the parameter. Then
the fixed disks are chosen in a small annulus. The deficit defines a family of metrics, and Lemma 3.2 gives
the maps for this family. At last the parameter is taken small enough for all tests.
-/

namespace SurfaceEmbedding.LocalCore

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]

/-- All data at a centre that are read in the plane: the fixed disks in an annulus inside the ball of radius
`a`, and the map `Φ`. It induces `g - δ T` on the ball of radius `b₀` and is linear off the ball of radius
`b₁`. -/
structure PlaneData (g : Met M) (φ : OpenPartialHomeomorph M (E 2)) (σ s κ θ a b₀ b₁ r₀ r₁ δ : ℝ)
    {N : ℕ} (d : Fin N → CoordDisk M) (b : Fin N → M → ℝ) (ψ : M → ℝ) (U : Set M)
    (Φ : E 2 → E 4) : Prop where
  κ_pos : 0 < κ
  δ_pos : 0 < δ
  a_le : a ≤ b₀
  lt : b₀ < b₁
  ring : Ring g φ a θ r₀ r₁ d b ψ U
  tests : Tests κ s θ a Φ
  pos : ∀ x v : E 2, v ≠ 0 → 0 < inner ℝ v (firstTwo (fderiv ℝ Φ x v))
  linear : ∀ x, b₁ ≤ ‖x‖ → Φ x = incl (σ • x)
  norm_le : ∀ x, ‖Φ x‖ ≤ 2 * ‖x‖
  induced : ∀ x ∈ Metric.ball (0 : E 2) b₀,
    inducedMat Φ x = metMat g φ x - δ • tenMat (ringTen g d b ψ) φ x
  short : ∀ x, b₀ ≤ ‖x‖ → ‖x‖ ≤ b₁ → (metMat g φ x - inducedMat Φ x).PosDef
  hess : ∀ i, ∀ q ∈ (d i).closedDisk, 0 < (d i).hess (shifted (fun q => g.inner q)
    ((∑ j with j < i, (d j).sq fun q => b j q ^ 2) - ringTen g d b ψ) δ) q

theorem exists_planeData (h32 : Lemma32) (hcomp : Compression) (hang : AngularTests)
    (hdisk : AnnulusDisks.{u}) [T2Space M] [SecondCountableTopology M] {g : Met M}
    {φ : OpenPartialHomeomorph M (E 2)} {p : M} {R : ℝ} (hφ : IsNormalChart g φ p R)
    (hK : curvLocal (metMat g φ) 0 < 0) {s : ℝ} (hs : s = 1 ∨ s = -1) {σ ρ : ℝ} (hσ : 0 < σ)
    (hσ1 : σ < 1) (hρ : 0 < ρ) :
    ∃ (κ θ a b₀ b₁ r₀ r₁ δ : ℝ) (N : ℕ) (d : Fin N → CoordDisk M) (b : Fin N → M → ℝ) (ψ : M → ℝ)
      (U : Set M) (Φ : E 2 → E 4), b₁ < R ∧ b₁ < ρ ∧
        PlaneData g φ σ s κ θ a b₀ b₁ r₀ r₁ δ d b ψ U Φ := by
  have hκ : 0 < √(-curvLocal (metMat g φ) 0 / 2) := Real.sqrt_pos.2 (by linarith)
  have hsub : Metric.ball (0 : E 2) R ⊆ φ.target :=
    Metric.ball_subset_closedBall.trans hφ.closedBall_subset
  obtain ⟨r, hr, hrR, I, hI, -, -, hjet, hfam⟩ := h32 R (metMat g φ) s hφ.pos hs hφ.mat.smooth
    hφ.mat.posDef hφ.mat.center (fderiv_center hφ.pos hφ.mat) hK
  obtain ⟨a₀, ha₀, -, θ, hθ, hang'⟩ := hang r _ s I hr hκ hs hI hjet
  obtain ⟨b₀, b₁, hb₀, hb, hbr, hbρ, hcomp'⟩ := hcomp R r σ ρ (metMat g φ) I hφ.mat hσ hσ1 hr hrR.le hρ
    hI hjet.value hjet.deriv
  have ha : 0 < min a₀ b₀ := lt_min ha₀ hb₀
  have haR : min a₀ b₀ ≤ R := (min_le_right _ _).trans (hb.trans (hbr.trans hrR)).le
  obtain ⟨r₀, r₁, N, d, b, ψ, U, hring⟩ := exists_ring hdisk hφ ha haR hθ
  have hr₁ : r₁ < b₀ := hring.lt_a.trans_le (min_le_right _ _)
  have hsub₁ : Metric.ball (0 : E 2) r₁ ⊆ φ.target :=
    (Metric.ball_subset_ball (hring.lt_a.le.trans haR)).trans hsub
  obtain ⟨δ₀, hδ₀, J, hJ, hJ0, hJδ⟩ := hfam _ (hring.metricFamily hφ haR)
  obtain ⟨δ₁, hδ₁, hδ₁₀, htests⟩ := hang' δ₀ J hδ₀ hJ hJ0 fun δ hδ => (hJδ δ hδ).2.2
  obtain ⟨δ₂, hδ₂, hΦ⟩ := hcomp' δ₀ J hδ₀ hJ hJ0
    (fun δ hδ => ⟨(hJδ δ hδ).2.2.value, (hJδ δ hδ).2.2.deriv⟩) fun δ hδ x hx hbx => by
      rw [(hJδ δ hδ).2.1 x hx]
      exact hring.family_out hsub₁ (hsub (Metric.ball_subset_ball hrR.le hx)) (hr₁.le.trans hbx) δ
  obtain ⟨δ₃, hδ₃, hhess⟩ := hring.exists_hess
  obtain ⟨δ, hδ, hδm⟩ : ∃ δ, 0 < δ ∧ δ < min δ₁ (min δ₂ δ₃) :=
    exists_between (lt_min hδ₁ (lt_min hδ₂ hδ₃))
  have h1 : δ < δ₁ := hδm.trans_le (min_le_left _ _)
  have h2 : δ < δ₂ := hδm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : δ < δ₃ := hδm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have h0 : δ ∈ Ioo (-δ₀) δ₀ := ⟨by linarith, h1.trans_le hδ₁₀⟩
  obtain ⟨Φ, k1, k2, k3, k4, k5, k6⟩ := hΦ δ ⟨hδ, h2⟩
  obtain ⟨t1, t2, t3⟩ := htests δ ⟨hδ, h1⟩
  refine ⟨_, θ, min a₀ b₀, b₀, b₁, r₀, r₁, δ, N, d, b, ψ, U, Φ, hbr.trans hrR, hbρ, hκ, hδ,
    min_le_right _ _, hb, hring, ?_, k6, k3, k5, fun x hx => ?_, k4, hhess δ ⟨hδ, h3⟩⟩
  · refine tests_congr ha k1 (injective_of_firstTwo k6) (hJδ δ h0).2.2.deriv (fun x hx => ?_)
      (fun x hx => (t1 x (Metric.ball_subset_ball (min_le_left _ _) hx)).2)
      (fun x hx => t2 x (Metric.ball_subset_ball (min_le_left _ _) hx)) t3
    exact k2 x (Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_right _ _) hx))
  · have h4 : Φ =ᶠ[𝓝 x] J δ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz
        using k2 z (Metric.ball_subset_closedBall hz)
    rw [inducedMat_congr h4]
    exact (hJδ δ h0).2.1 x (Metric.ball_subset_ball (hb.trans hbr).le hx)

end SurfaceEmbedding.LocalCore
