-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.CrossingControl.Frames

@[expose] public section

/-!
# The second form of a map that is given in a chart

Here the map on the surface is only known near the point, by its expression in a chart.
-/

namespace SurfaceEmbedding.ChartTransfer

open Set Topology Manifold Filter
open scoped Manifold ContDiff

section Read

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] {F : M → E 4}
  {φ : OpenPartialHomeomorph M (E 2)} {p : M} {Ψ : E 2 → E 4}

/-- The derivative of a map with the expression `Ψ` in the chart `φ`. -/
theorem dmap_of_read (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M) (hp : p ∈ φ.source)
    (hΨ : ContDiffAt ℝ ∞ Ψ (φ p)) (h : F =ᶠ[𝓝 p] Ψ ∘ φ) (v : TangentSpace (𝓡 2) p) :
    dmap F p v = fderiv ℝ Ψ (φ p) (mfderiv (𝓡 2) (𝓡 2) φ p v) := by
  have h2 : MDifferentiableAt (𝓡 2) (𝓡 4) Ψ (φ p) :=
    (hΨ.differentiableAt (by simp)).mdifferentiableAt
  have h3 := mfderiv_comp p h2 ((chart_mdifferentiable hφ).mdifferentiableAt hp)
  rw [dmap, h.mfderiv_eq, h3, mfderiv_eq_fderiv]
  rfl

theorem normalSpace_of_read [IsManifold (𝓡 2) ∞ M] (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ φ.source) (hΨ : ContDiffAt ℝ ∞ Ψ (φ p)) (h : F =ᶠ[𝓝 p] Ψ ∘ φ) :
    normalSpace F p = (LinearMap.range (fderiv ℝ Ψ (φ p)).toLinearMap)ᗮ := by
  rw [normalSpace]
  congr 1
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨mfderiv (𝓡 2) (𝓡 2) φ p v, (dmap_of_read hφ hp hΨ h v).symm⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨u, rfl⟩ := (mdifferentiable_of_mem hφ).mfderiv_surjective hp v
    exact ⟨u, dmap_of_read hφ hp hΨ h u⟩

/-- The second form of a map with the expression `Ψ` in the chart `φ`. -/
theorem secondForm_of_read [IsManifold (𝓡 2) ∞ M] (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hp : p ∈ φ.source) (hΨ : ContDiffAt ℝ ∞ Ψ (φ p)) (h : F =ᶠ[𝓝 p] Ψ ∘ φ) (v w : E 2) :
    secondForm F p v w = (LinearMap.range (fderiv ℝ Ψ (φ p)).toLinearMap)ᗮ.starProjection
      (fderiv ℝ (fderiv ℝ Ψ) (φ p) (mfderiv (𝓡 2) (𝓡 2) φ p v) (mfderiv (𝓡 2) (𝓡 2) φ p w)) := by
  set χ := chartAt (E 2) p with hχdef
  have hχ : χ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas p
  have hpχ : p ∈ χ.source := mem_chart_source _ p
  have hy := χ.map_source hpχ
  have hinv : χ.symm (χ p) = p := χ.left_inv hpχ
  set ψ := φ ∘ χ.symm with hψdef
  have hψp : ψ (χ p) = φ p := by simp [hψdef, hinv]
  have hψ : ContDiffAt ℝ ∞ ψ (χ p) := contDiffAt_chart_change hφ hχ hy (by rwa [hinv])
  have hG : ContDiffAt ℝ ∞ Ψ (ψ (χ p)) := by rwa [hψp]
  have h1 : F ∘ χ.symm =ᶠ[𝓝 (χ p)] Ψ ∘ ψ := by
    filter_upwards [(χ.continuousAt_symm hy).eventually (by rwa [hinv])] with z hz
    exact hz
  have hd : ∀ v : E 2, (mfderiv (𝓡 2) (𝓡 2) φ p v : E 2) = fderiv ℝ ψ (χ p) v := fun v =>
    CrossingControl.mfderiv_eq_fderiv_chartAt ((mdifferentiable_of_mem hφ).mdifferentiableAt hp) v
  have hN := normalSpace_of_read hφ hp hΨ h
  have h0 : (LinearMap.range (fderiv ℝ Ψ (φ p)).toLinearMap)ᗮ.starProjection
      (fderiv ℝ Ψ (φ p) (fderiv ℝ (fderiv ℝ ψ) (χ p) v w)) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero ⟨_, rfl⟩
  rw [secondForm, secondFormIn, h1.fderiv.fderiv_eq, fderiv_fderiv_comp hG hψ, map_add, hψp]
  simp only [hN]
  rw [h0, zero_add]
  exact congrArg₂ (fun a b => (LinearMap.range (fderiv ℝ Ψ (φ p)).toLinearMap)ᗮ.starProjection
    (fderiv ℝ (fderiv ℝ Ψ) (φ p) a b)) (hd v).symm (hd w).symm

end Read

section Plane

variable {Φ : E 2 → E 4} {x : E 2}

/-- The second form of a map on the plane. -/
theorem secondForm_plane (hΦ : ContDiffAt ℝ ∞ Φ x) (v w : E 2) :
    secondForm Φ x v w = (LinearMap.range (fderiv ℝ Φ x).toLinearMap)ᗮ.starProjection
      (fderiv ℝ (fderiv ℝ Φ) x v w) := by
  have h1 : OpenPartialHomeomorph.refl (E 2) ∈ IsManifold.maximalAtlas (𝓡 2) ∞ (E 2) := by
    have h := IsManifold.chart_mem_maximalAtlas (I := 𝓡 2) (n := ∞) x
    rwa [chartAt_self_eq] at h
  have h2 := secondForm_of_read (F := Φ) (Ψ := Φ) (p := x) h1 (mem_univ x) hΦ
    (EventuallyEq.refl _ _) v w
  have h3 : ∀ u : E 2,
      (mfderiv (𝓡 2) (𝓡 2) (OpenPartialHomeomorph.refl (E 2)) x u : E 2) = u := fun u => by
    have h4 : mfderiv (𝓡 2) (𝓡 2) (OpenPartialHomeomorph.refl (E 2)) x =
        ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) x) := mfderiv_id
    exact congrArg (fun L => L u) h4
  refine h2.trans ?_
  exact congrArg₂ (fun a b => (LinearMap.range (fderiv ℝ Φ x).toLinearMap)ᗮ.starProjection
    (fderiv ℝ (fderiv ℝ Φ) x a b)) (h3 v) (h3 w)

/-- An orthogonal projection after a linear isometry. -/
theorem starProjection_map_orthogonal (A : E 4 ≃ₗᵢ[ℝ] E 4) (K : Submodule ℝ (E 4)) (u : E 4) :
    (K.map (A.toLinearEquiv : E 4 →ₗ[ℝ] E 4))ᗮ.starProjection (A u) = A (Kᗮ.starProjection u) := by
  simp only [← Submodule.map_orthogonal_equiv]
  rw [Submodule.starProjection_map_apply, A.symm_apply_apply]

variable (A : E 4 ≃ₗᵢ[ℝ] E 4) (y : E 4)

theorem fderiv_add_isometry (hΦ : DifferentiableAt ℝ Φ x) :
    fderiv ℝ (fun z => y + A (Φ z)) x =
      (A.toContinuousLinearEquiv : E 4 →L[ℝ] E 4).comp (fderiv ℝ Φ x) :=
  (((A.toContinuousLinearEquiv : E 4 →L[ℝ] E 4).hasFDerivAt.comp x hΦ.hasFDerivAt).const_add y).fderiv

theorem fderiv_fderiv_add_isometry (hΦ : ContDiffAt ℝ ∞ Φ x) (v w : E 2) :
    fderiv ℝ (fderiv ℝ fun z => y + A (Φ z)) x v w = A (fderiv ℝ (fderiv ℝ Φ) x v w) := by
  have h1 : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 1 Φ z := (hΦ.of_le (by simp)).eventually (by simp)
  have h2 : fderiv ℝ (fun z => y + A (Φ z)) =ᶠ[𝓝 x] fun z =>
      (A.toContinuousLinearEquiv : E 4 →L[ℝ] E 4).comp (fderiv ℝ Φ z) := by
    filter_upwards [h1] with z hz using fderiv_add_isometry A y (hz.differentiableAt (by simp))
  have h3 : DifferentiableAt ℝ (fderiv ℝ Φ) x := (contDiffAt_fderiv hΦ).differentiableAt (by simp)
  rw [h2.fderiv_eq, fderiv_clm_comp (differentiableAt_const _) h3]
  simp

/-- The normal part of the second derivative of `y + A Φ`. -/
theorem normal_add_isometry (hΦ : ContDiffAt ℝ ∞ Φ x) (v w : E 2) :
    (LinearMap.range (fderiv ℝ (fun z => y + A (Φ z)) x).toLinearMap)ᗮ.starProjection
        (fderiv ℝ (fderiv ℝ fun z => y + A (Φ z)) x v w) = A (secondForm Φ x v w) := by
  have h1 : LinearMap.range (fderiv ℝ (fun z => y + A (Φ z)) x).toLinearMap =
      (LinearMap.range (fderiv ℝ Φ x).toLinearMap).map (A.toLinearEquiv : E 4 →ₗ[ℝ] E 4) := by
    rw [fderiv_add_isometry A y (hΦ.differentiableAt (by simp)), ← LinearMap.range_comp]
    rfl
  rw [fderiv_fderiv_add_isometry A y hΦ, secondForm_plane hΦ]
  simp only [h1]
  exact starProjection_map_orthogonal A _ _

end Plane

end SurfaceEmbedding.ChartTransfer
