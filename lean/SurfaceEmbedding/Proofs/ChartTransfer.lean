-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Paper.Core
public import SurfaceEmbedding.Proofs.ChartTransfer.Change
public import SurfaceEmbedding.Proofs.ChartTransfer.SecondForm

@[expose] public section

/-!
# The curvature and the second form in any chart
-/

namespace SurfaceEmbedding

open Set Topology Manifold Filter
open scoped Manifold ContDiff

universe u

namespace ChartTransfer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]

/-- The curvature of a metric is the same in two charts. -/
theorem curvLocal_metMat_eq (g : Met M) {φ χ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hχ : χ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {p : M}
    (hp : p ∈ φ.source) (hp' : p ∈ χ.source) :
    curvLocal (metMat g χ) (χ p) = curvLocal (metMat g φ) (φ p) := by
  have hS := isSmoothSym_met g
  have hP : IsPos (fun p => g.inner p : Ten M) := g.pos
  have hinv : χ.symm (χ p) = p := χ.left_inv hp'
  set W' : Set (E 2) := χ.target ∩ χ.symm ⁻¹' φ.source with hW'
  have h1 : ∀ z ∈ W', ContDiffAt ℝ ∞ (φ ∘ χ.symm) z := fun z hz =>
    contDiffAt_chart_change hφ hχ hz.1 hz.2
  have h2 := curvLocal_change (G := metMat g φ) (G' := metMat g χ) (ψ := φ ∘ χ.symm) (W := φ.target)
    (W' := W') (y := χ p) φ.open_target (χ.isOpen_inter_preimage_symm φ.open_source)
    (fun z hz => (h1 z hz).contDiffWithinAt) (fun z hz => φ.map_source hz.2)
    (fun i j => hS.2 φ hφ i j) (fun x hx => hP.posDef_tenMat hS.1 hφ hx)
    (fun z hz => hP.posDef_tenMat hS.1 hχ hz.1)
    (fun z hz => tenMat_change (fun p => g.inner p : Ten M) hφ hχ hz.1 hz.2)
    ⟨χ.map_source hp', by rwa [mem_preimage, hinv]⟩
  rw [h2, Function.comp_apply, hinv]

end ChartTransfer

open ChartTransfer

/-- The Gaussian curvature may be computed in every chart. -/
theorem curvatureInvariance : Paper.CurvatureInvariance.{u} := by
  intro M _ _ _ g φ hφ p hp
  exact curvLocal_metMat_eq g hφ (IsManifold.chart_mem_maximalAtlas p) hp (mem_chart_source _ p)

/-- The second fundamental form may be computed in every chart. -/
theorem secondFormTransfer : Paper.SecondFormTransfer.{u} := by
  rintro M _ _ _ F φ B Φ A y hφ hB hBt hΦ - hF _ ⟨x, hx, rfl⟩ v w
  have hxt := hBt hx
  have hr : φ (φ.symm x) = x := φ.right_inv hxt
  have hp := φ.map_target hxt
  have hc : ContDiffAt ℝ ∞ Φ (φ (φ.symm x)) := by
    rw [hr]
    exact hΦ.contDiffAt (hB.mem_nhds hx)
  have hΨ : ContDiffAt ℝ ∞ (fun z => y + A (Φ z)) (φ (φ.symm x)) :=
    contDiffAt_const.add (A.toContinuousLinearEquiv.contDiff.contDiffAt.comp _ hc)
  have h1 : F =ᶠ[𝓝 (φ.symm x)] (fun z => y + A (Φ z)) ∘ φ := by
    filter_upwards [φ.open_source.mem_nhds hp,
      (φ.continuousAt hp).eventually (hB.mem_nhds (by rwa [hr]))] with q hq hq'
    have h2 := hF (φ q) hq'
    rwa [φ.left_inv hq] at h2
  exact (secondForm_of_read hφ hp hΨ h1 v w).trans (normal_add_isometry A y hc _ _)

end SurfaceEmbedding
