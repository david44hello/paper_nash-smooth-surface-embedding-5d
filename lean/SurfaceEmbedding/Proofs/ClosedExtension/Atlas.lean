-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Proofs.MeanCurvature
public import SurfaceEmbedding.Proofs.ObliqueInjectivity.Charts

@[expose] public section

/-!
# The smooth structure defined by an immersion

Let `Φ` be a map of a topological space `S` into `ℝⁿ`. If `S` has charts in which `Φ` is a smooth
immersion, all charts of this kind are smoothly compatible, and `S` is a smooth surface with the
immersion `Φ`.
-/

namespace SurfaceEmbedding.ClosedExtension

open Set Topology Manifold Filter
open scoped Manifold ContDiff

section LeftInverse

variable {n : ℕ}

/-- An immersion has a smooth left inverse near each point. -/
theorem exists_left_inverse {g : E 2 → E n} {y : E 2} (hg : ContDiffAt ℝ ∞ g y)
    (hi : Function.Injective (fderiv ℝ g y)) :
    ∃ L : E n → E 2, ContDiffAt ℝ ∞ L (g y) ∧ ∀ᶠ x in 𝓝 y, L (g x) = x := by
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective (fderiv ℝ g y).toLinearMap
    (LinearMap.ker_eq_bot.2 hi)
  set Q : E n →L[ℝ] E 2 := LinearMap.toContinuousLinearMap P with hQ
  have h1 : ContDiffAt ℝ ∞ (fun x => Q (g x)) y := Q.contDiff.contDiffAt.comp y hg
  have h2 : HasFDerivAt (fun x => Q (g x))
      ((ContinuousLinearEquiv.refl ℝ (E 2) : E 2 ≃L[ℝ] E 2) : E 2 →L[ℝ] E 2) y := by
    have h3 := Q.hasFDerivAt.comp y (hg.differentiableAt (by simp)).hasFDerivAt
    have h4 : Q.comp (fderiv ℝ g y) =
        ((ContinuousLinearEquiv.refl ℝ (E 2) : E 2 ≃L[ℝ] E 2) : E 2 →L[ℝ] E 2) :=
      ContinuousLinearMap.ext fun v => LinearMap.congr_fun hP v
    rw [← h4]
    exact h3
  let G := h1.toOpenPartialHomeomorph _ h2 (by simp)
  have hy : y ∈ G.source := h1.mem_toOpenPartialHomeomorph_source h2 (by simp)
  have h5 : ContDiffAt ℝ ∞ G.symm (Q (g y)) := by
    have h6 : G.symm (Q (g y)) = y := G.left_inv hy
    refine G.contDiffAt_symm (f₀' := ContinuousLinearEquiv.refl ℝ (E 2)) (G.map_source hy) ?_ ?_
    · exact h6.symm ▸ h2
    · exact h6.symm ▸ h1
  refine ⟨fun z => G.symm (Q z), h5.comp (g y) Q.contDiff.contDiffAt, ?_⟩
  filter_upwards [G.open_source.mem_nhds hy] with x hx using G.left_inv hx

end LeftInverse

section Atlas

variable {S : Type*} [TopologicalSpace S] {n : ℕ} {Φ : S → E n}

/-- A chart in which `Φ` is a smooth immersion. -/
structure GoodChart (Φ : S → E n) (c : OpenPartialHomeomorph S (E 2)) : Prop where
  smooth : ContDiffOn ℝ ∞ (Φ ∘ c.symm) c.target
  inj : ∀ y ∈ c.target, Function.Injective (fderiv ℝ (Φ ∘ c.symm) y)

/-- Two charts in which `Φ` is a smooth immersion are compatible. -/
theorem GoodChart.contDiffAt_transition {c c' : OpenPartialHomeomorph S (E 2)}
    (h : GoodChart Φ c) (h' : GoodChart Φ c') {y : E 2} (hy : y ∈ c.target)
    (hy' : c.symm y ∈ c'.source) : ContDiffAt ℝ ∞ (c' ∘ c.symm) y := by
  have h1 := c'.map_source hy'
  obtain ⟨L, hL, hinv⟩ := exists_left_inverse
    (h'.smooth.contDiffAt (c'.open_target.mem_nhds h1)) (h'.inj _ h1)
  have hc : ContinuousAt (c' ∘ c.symm) y :=
    (c'.continuousAt hy').comp (c.continuousAt_symm hy)
  have h2 : ∀ᶠ x in 𝓝 y, c.symm x ∈ c'.source :=
    (c.continuousAt_symm hy).preimage_mem_nhds (c'.open_source.mem_nhds hy')
  have h3 : (Φ ∘ c'.symm) (c' (c.symm y)) = (Φ ∘ c.symm) y := by
    simp [c'.left_inv hy']
  rw [h3] at hL
  refine (hL.comp y (h.smooth.contDiffAt (c.open_target.mem_nhds hy))).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually hinv, h2] with x hx hx'
  simp only [Function.comp_apply, c'.left_inv hx'] at hx ⊢
  exact hx.symm

/-- The atlas of all charts in which `Φ` is a smooth immersion. -/
@[instance_reducible]
noncomputable def immersedCharts (Φ : S → E n) (h : ∀ s, ∃ c, s ∈ c.source ∧ GoodChart Φ c) :
    ChartedSpace (E 2) S where
  atlas := {c | GoodChart Φ c}
  chartAt s := (h s).choose
  mem_chart_source s := (h s).choose_spec.1
  chart_mem_atlas s := (h s).choose_spec.2

variable (h : ∀ s, ∃ c, s ∈ c.source ∧ GoodChart Φ c)

theorem isManifold_immersed : letI := immersedCharts Φ h; IsManifold (𝓡 2) ∞ S := by
  let := immersedCharts Φ h
  refine isManifold_of_contDiffOn (𝓡 2) ∞ S ?_
  intro c c' hc hc' x hx
  exact (GoodChart.contDiffAt_transition hc hc' hx.1.1 hx.1.2).contDiffWithinAt

theorem GoodChart.mem_maximalAtlas {c : OpenPartialHomeomorph S (E 2)} (hc : GoodChart Φ c) :
    letI := immersedCharts Φ h; c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S := by
  let := immersedCharts Φ h
  have := isManifold_immersed h
  exact IsManifold.subset_maximalAtlas hc

theorem imm_immersed : letI := immersedCharts Φ h; Imm Φ := by
  let := immersedCharts Φ h
  have := isManifold_immersed h
  have hs : Smooth Φ := by
    intro s
    obtain ⟨c, hsc, hc⟩ := h s
    have h1 : ContMDiffAt (𝓡 2) (𝓡 n) ∞ (Φ ∘ c.symm) (c s) :=
      (hc.smooth.contDiffAt (c.open_target.mem_nhds (c.map_source hsc))).contMDiffAt
    refine (h1.comp s (contMDiffAt_of_mem_maximalAtlas (hc.mem_maximalAtlas h) hsc)).congr_of_eventuallyEq
      ?_
    filter_upwards [c.open_source.mem_nhds hsc] with q hq
    simp [c.left_inv hq]
  refine ⟨hs, fun s => ?_⟩
  obtain ⟨c, hsc, hc⟩ := h s
  exact Oblique.injective_dmap hs (hc.mem_maximalAtlas h) hsc (hc.inj _ (c.map_source hsc))

end Atlas

section Lift

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (E 2) N] {n : ℕ} {Φ : N → E n}

theorem Imm.injective_read (hΦ : Imm Φ) {φ : OpenPartialHomeomorph N (E 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ N) {x : E 2} (hx : x ∈ φ.target) :
    Function.Injective (fderiv ℝ (Φ ∘ φ.symm) x) := by
  intro v w hvw
  rw [fderiv_read hΦ.1 hφ hx, fderiv_read hΦ.1 hφ hx] at hvw
  exact (chart_mdifferentiable hφ).symm.mfderiv_injective hx (hΦ.2 _ hvw)

variable [IsManifold (𝓡 2) ∞ N] {X : Type*} [TopologicalSpace X] [ChartedSpace (E 2) X]

/-- A continuous map into a surface is smooth if its composition with an immersion is smooth. -/
theorem contMDiffAt_of_comp (hΦ : Imm Φ) {f : X → N} {x : X} (hf : ContinuousAt f x)
    (hs : ContMDiffAt (𝓡 2) (𝓡 n) ∞ (Φ ∘ f) x) : ContMDiffAt (𝓡 2) (𝓡 2) ∞ f x := by
  set φ := chartAt (E 2) (f x) with hφd
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ N := IsManifold.chart_mem_maximalAtlas (f x)
  have hx : f x ∈ φ.source := mem_chart_source _ _
  have h1 := φ.map_source hx
  obtain ⟨L, hL, hinv⟩ := exists_left_inverse
    ((contDiffOn_read hΦ.1 hφ).contDiffAt (φ.open_target.mem_nhds h1)) (Imm.injective_read hΦ hφ h1)
  have h2 : (Φ ∘ φ.symm) (φ (f x)) = (Φ ∘ f) x := by simp [φ.left_inv hx]
  rw [h2] at hL
  have h3 : ∀ᶠ q in 𝓝 x, f q ∈ φ.source := hf.preimage_mem_nhds (φ.open_source.mem_nhds hx)
  have h4 : ∀ᶠ q in 𝓝 x, L (Φ (f q)) = φ (f q) := by
    filter_upwards [((φ.continuousAt hx).comp hf).eventually hinv, h3] with q hq hq'
    simpa only [Function.comp_apply, φ.left_inv hq'] using hq
  have h5 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun q => L (Φ (f q))) x := hL.contMDiffAt.comp x hs
  have h6 : φ.symm (L (Φ (f x))) = f x := by rw [h4.self_of_nhds, φ.left_inv hx]
  have h7 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ φ.symm (L (Φ (f x))) := by
    rw [h4.self_of_nhds]
    exact contMDiffAt_symm_of_mem_maximalAtlas hφ h1
  refine (h7.comp x h5).congr_of_eventuallyEq ?_
  filter_upwards [h3, h4] with q hq hq'
  simp only [Function.comp_apply]
  rw [hq', φ.left_inv hq]

end Lift

end SurfaceEmbedding.ClosedExtension
