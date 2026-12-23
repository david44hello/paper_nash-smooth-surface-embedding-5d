-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All

@[expose] public section

/-!
# The metric induced by an immersion

The metric induced by a smooth immersion of a surface into a Euclidean space, and its matrix in a
chart.
-/

namespace SurfaceEmbedding.ProjPlane

open Set Topology Bundle Manifold Bornology
open scoped Manifold ContDiff

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The pullback of the inner product by a linear map. -/
noncomputable def pullInner (A : E 2 →L[ℝ] F) : E 2 →L[ℝ] E 2 →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (E 2) F ℝ).flip A).comp ((innerSL ℝ (E := F)).comp A)

theorem pullInner_apply (A : E 2 →L[ℝ] F) (v w : E 2) :
    pullInner A v w = inner ℝ (A v) (A w) := rfl

theorem contDiff_pullInner : ContDiff ℝ ∞ (pullInner : (E 2 →L[ℝ] F) → _) := by
  unfold pullInner
  exact ((ContinuousLinearMap.compL ℝ (E 2) F ℝ).flip.contDiff).clm_comp
    (contDiff_const.clm_comp contDiff_id)

theorem isVonNBounded_pullInner {A : E 2 →L[ℝ] F} (hA : Function.Injective A) :
    IsVonNBounded ℝ {v : E 2 | pullInner A v v < 1} := by
  obtain ⟨K, -, hK⟩ := A.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hA)
  refine NormedSpace.isVonNBounded_of_isBounded ℝ
    ((Metric.isBounded_ball (x := (0 : E 2)) (r := K + 1)).subset fun v hv => ?_)
  have h1 : ‖A v‖ < 1 := by
    have h2 : ‖A v‖ ^ 2 < 1 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hv
    nlinarith [norm_nonneg (A v)]
  have h3 : ‖v‖ ≤ K * ‖A v‖ := by
    simpa using hK.le_mul_dist v 0
  have h4 : (K : ℝ) * ‖A v‖ ≤ K * 1 := mul_le_mul_of_nonneg_left h1.le K.2
  rw [mem_ball_zero_iff]
  linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]

/-- The derivative of a map into a vector space, as a map on `ℝ²`. -/
noncomputable def der (f : M → F) (p : M) : E 2 →L[ℝ] F := mfderiv (𝓡 2) 𝓘(ℝ, F) f p

theorem contMDiffAt_pullInner {f : M → F} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, F) ∞ f) (x : M) :
    ContMDiffAt (𝓡 2) 𝓘(ℝ, E 2 →L[ℝ] E 2 →L[ℝ] ℝ) ∞
      (fun b => pullInner (inTangentCoordinates (𝓡 2) 𝓘(ℝ, F) id f (der f) x b)) x :=
  (contDiff_pullInner.contMDiff.contMDiffAt).comp x
    ((hf x).mfderiv_const (m := ∞) (by simp))

/-- The pullback of the inner product by the derivative, on the tangent space. -/
noncomputable def tangentInner (f : M → F) (p : M) :
    TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ := pullInner (der f p)

theorem contMDiff_tangentInner {f : M → F} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, F) ∞ f) :
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, E 2 →L[ℝ] E 2 →L[ℝ] ℝ)) ∞
      (fun b : M => TotalSpace.mk' (E 2 →L[ℝ] E 2 →L[ℝ] ℝ)
        (E := fun p : M => TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p →L[ℝ] ℝ)
        b (tangentInner f b)) := by
  intro x
  rw [contMDiffAt_section]
  refine (contMDiffAt_pullInner hf x).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt (E 2) (TangentSpace (𝓡 2)) x).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt (E 2) (TangentSpace (𝓡 2)) x)] with y hy
  ext v w
  rw [hom_trivializationAt_apply]
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, inTangentCoordinates,
    pullInner_apply, Trivialization.linearMapAt_apply]
  exact congrArg (fun L : E 2 →L[ℝ] ℝ => L w) (ite_eq_left ⟨hy, trivial⟩)

/-- The metric induced by a smooth immersion. -/
noncomputable def inducedMet (f : M → F) (hf : ContMDiff (𝓡 2) 𝓘(ℝ, F) ∞ f)
    (himm : ∀ p, Function.Injective (der f p)) : Met M where
  inner p := tangentInner f p
  symm _ _ _ := real_inner_comm _ _
  pos p _ hv := real_inner_self_pos.2 fun h => hv (himm p (h.trans (map_zero (der f p)).symm))
  isVonNBounded p := isVonNBounded_pullInner (himm p)
  contMDiff := contMDiff_tangentInner hf

omit [IsManifold (𝓡 2) ∞ M] in
/-- The chain rule for a map read in a chart. -/
theorem fderiv_comp_symm {f : M → F} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, F) ∞ f)
    {φ : OpenPartialHomeomorph M (E 2)} (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2}
    (hx : x ∈ φ.target) (v : E 2) :
    fderiv ℝ (f ∘ φ.symm) x v = der f (φ.symm x) (mfderiv (𝓡 2) (𝓡 2) φ.symm x v) := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) φ.symm x :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, F) f (φ.symm x) := (hf _).mdifferentiableAt (by simp)
  have h3 : mfderiv (𝓡 2) 𝓘(ℝ, F) (f ∘ φ.symm) x v = fderiv ℝ (f ∘ φ.symm) x v := by
    rw [mfderiv_eq_fderiv]
    rfl
  rw [← h3, mfderiv_comp x h2 h1]
  rfl

/-- The matrix of the induced metric in a chart. -/
theorem metMat_inducedMet (f : M → F) (hf : ContMDiff (𝓡 2) 𝓘(ℝ, F) ∞ f)
    (himm : ∀ p, Function.Injective (der f p)) {φ : OpenPartialHomeomorph M (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) {x : E 2} (hx : x ∈ φ.target) :
    metMat (inducedMet f hf himm) φ x =
      .of fun i j => inner ℝ (fderiv ℝ (f ∘ φ.symm) x (e i)) (fderiv ℝ (f ∘ φ.symm) x (e j)) := by
  ext i j
  rw [Matrix.of_apply, fderiv_comp_symm hf hφ hx, fderiv_comp_symm hf hφ hx]
  rfl

end SurfaceEmbedding.ProjPlane
