-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.GaussFormula
public import SurfaceEmbedding.Defs.All
public import SurfaceEmbedding.Proofs.ProjectivePlane.InducedMetric
public import SurfaceEmbedding.Proofs.ProjectivePlane.Veronese

@[expose] public section

/-!
# The round projective plane
-/

namespace SurfaceEmbedding

open Set Topology Manifold
open scoped Manifold ContDiff

namespace ProjPlane

attribute [local instance] chartedRP2 isManifold_RP2

theorem chart_mem_maximalAtlas (v : S2) : chart v ∈ IsManifold.maximalAtlas (𝓡 2) ∞ RP2 :=
  IsManifold.subset_maximalAtlas (mem_range_self v)

theorem contMDiff_verRP : ContMDiff (𝓡 2) 𝓘(ℝ, E33) ∞ verRP := by
  intro q
  set c := chartAt (E 2) q with hc
  have hq : q ∈ c.source := mem_chart_source (E 2) q
  have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ c q := contMDiffAt_of_mem_maximalAtlas
    (chart_mem_maximalAtlas q.out) hq
  have h2 : ContMDiff (𝓡 2) 𝓘(ℝ, E33) ∞ (ver ∘ sy q.out) :=
    (contDiff_ver.comp (contDiff_sy _)).contMDiff
  refine ((h2 _).comp q h1).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hq] with p hp
  exact congrArg verRP (c.left_inv hp).symm

theorem injective_der_verRP (q : RP2) : Function.Injective (der verRP q) := by
  set c := chartAt (E 2) q with hc
  have hq : q ∈ c.source := mem_chart_source (E 2) q
  let L : E 2 →L[ℝ] E 2 := mfderiv (𝓡 2) (𝓡 2) c.symm (c q)
  have h1 : ∀ v, fderiv ℝ (ver ∘ sy q.out) (c q) v = der verRP q (L v) := fun v => by
    have h2 := fderiv_comp_symm contMDiff_verRP (chart_mem_maximalAtlas q.out)
      (c.map_source hq) v
    rw [show (chart q.out).symm (c q) = q from c.left_inv hq] at h2
    exact h2
  have h3 : Function.Injective (fderiv ℝ (ver ∘ sy q.out) (c q)) :=
    injective_fderiv_ver (contDiff_sy _) (inner_sy _) (injective_fderiv_sy _ _)
  have h4 : Function.Injective L := fun a b hab => h3 (by rw [h1, h1, hab])
  have h5 : Function.Surjective L := 
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 h4
  intro a b hab
  obtain ⟨a, rfl⟩ := h5 a
  obtain ⟨b, rfl⟩ := h5 b
  rw [← h1, ← h1] at hab
  rw [h3 hab]

/-- The round metric of the projective plane, scaled by `2`. -/
noncomputable def roundMet : Met RP2 := inducedMet verRP contMDiff_verRP injective_der_verRP

theorem gaussK_roundMet_pos (q : RP2) : 0 < gaussK roundMet q := by
  have hq : chart q.out q ∈ (chart q.out).target :=
    (chart q.out).map_source (mem_chart_source (E 2) q)
  have h1 : metMat roundMet (chart q.out) =ᶠ[𝓝 (chart q.out q)] inducedMat (√2 • sy q.out) := by
    filter_upwards [(chart q.out).open_target.mem_nhds hq] with x hx
    rw [← inducedMat_scaled (contDiff_sy _) (inner_sy _)]
    exact metMat_inducedMet verRP contMDiff_verRP injective_der_verRP (chart_mem_maximalAtlas _) hx
  change 0 < curvLocal (metMat roundMet (chart q.out)) (chart q.out q)
  rw [curvLocal_congr h1]
  exact curvLocal_scaled_pos (contDiff_sy _) (inner_sy _) (injective_fderiv_sy _) _

end ProjPlane

open ProjPlane in
/-- There is a smooth projective plane with a metric of positive curvature. -/
theorem exists_positive_projective_plane :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (E 2) M) (_ : IsManifold (𝓡 2) ∞ M)
      (_ : T2Space M) (_ : SecondCountableTopology M) (_ : CompactSpace M) (_ : ConnectedSpace M)
      (g : Met M), Nonempty (M ≃ₜ RP2) ∧ ∀ p, 0 < gaussK g p :=
  ⟨RP2, inferInstance, chartedRP2, isManifold_RP2, t2_RP2, secondCountable_RP2, compact_RP2,
    connected_RP2, roundMet, ⟨Homeomorph.refl _⟩, gaussK_roundMet_pos⟩

end SurfaceEmbedding
