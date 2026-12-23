-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Realization
public import SurfaceEmbedding.Proofs.LoopConstruction
public import SurfaceEmbedding.Proofs.CrossingControl
public import SurfaceEmbedding.Proofs.SliceConvergence
public import SurfaceEmbedding.Proofs.ObliqueInjectivity

@[expose] public section

/-!
# Lemma 2.2 from the realization theorem
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter Paper
open scoped Manifold ContDiff

universe u

/-- Convergence in `C^q` includes convergence of lower order. -/
theorem TendstoCq.mono {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {n q q' : ℕ}
    {f : ℝ → M → E n} {F : M → E n} {S : Set M} (h : TendstoCq q f F S) (hq : q' ≤ q) :
    TendstoCq q' f F S := fun φ hφ K hK hKc k hk => h φ hφ K hK hKc k (hk.trans hq)

/-- Lemma 2.2, for convergence in `C^q` on the exterior, from the realization of velocity loops with that
order of convergence. -/
theorem lemma22At {q : ℕ} (hq : 2 ≤ q) (hR : RealizationAt.{u} q) : Lemma22At.{u} q := by
  intro M _ _ _ _ _ _ F n N d P a U h hU hdU
  obtain ⟨c₀, hc₀, hloop⟩ := exists_controlled_loop h
  obtain ⟨T, hT⟩ := exists_threshold h hU hdU c₀ hc₀
  obtain ⟨L, hL⟩ := hloop T
  obtain ⟨f, hf⟩ := hR M F (d 0) a L h.imm h.nonzero h.smooth h.pos h.zero
  obtain ⟨ν, hν⟩ := hT L hL q hq f hf
  have hsm : ∀ᶠ z in 𝓝[>] (0 : ℝ), Smooth (f z) := hf.imm.mono fun z hz => hz.1
  have hopen : IsOpen (d 0).carrier :=
    (d 0).round.isOpen_image_symm_of_subset_target Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans (d 0).closedBall_subset)
  have hunif : TendstoUniformly f F (𝓝[>] 0) :=
    tendstoUniformly_of_slices (d 0) hsm h.imm.1 hf.deriv_y
      (hf.exterior.tendstoUniformlyOn hopen.isClosed_compl.isCompact)
  refine ⟨f, ν, ?_, hunif, hf.exterior, fun k w hw hF => ?_⟩
  · filter_upwards [hf.imm, hf.metric, hν] with z h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · exact lift_interpolation_embeds hw hF hsm hunif
      (obliqueNear_of_asymptotics h.imm L h.hess_pos hsm hf.deriv_x hf.deriv_y (hf.exterior.mono hq))

end SurfaceEmbedding
