-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import SurfaceEmbedding.Defs.All
public import SurfaceEmbedding.Proofs.Isotopy
public import SurfaceEmbedding.Proofs.GaussFormula

@[expose] public section

/-!
# Maps of a quotient of the plane

A smooth map of the plane that respects the relation of a smooth quotient `M` descends to a smooth map
of `M`. If the first three coordinates of the plane map immerse, the projection of the last basis
vector to the normal plane gives a unit normal field.
-/

namespace SurfaceEmbedding.ClosedModels

open Set Topology Manifold Filter
open scoped Manifold ContDiff

section Projection

variable {F : E 2 → E 4} {x : E 2}

/-- The projection of a constant vector to the normal plane of a map of the plane. -/
noncomputable def normalPart (F : E 2 → E 4) (c : E 4) (x : E 2) : E 4 :=
  (LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ.starProjection c

/-- The first tangential coefficient of `c`, times the determinant of the metric. -/
noncomputable def coefA (F : E 2 → E 4) (c : E 4) (x : E 2) : ℝ :=
  inducedMat F x 1 1 * inner ℝ c (pdv 0 F x) - inducedMat F x 0 1 * inner ℝ c (pdv 1 F x)

/-- The second tangential coefficient of `c`, times the determinant of the metric. -/
noncomputable def coefB (F : E 2 → E 4) (c : E 4) (x : E 2) : ℝ :=
  inducedMat F x 0 0 * inner ℝ c (pdv 1 F x) - inducedMat F x 0 1 * inner ℝ c (pdv 0 F x)

theorem normalPart_eq (himm : Function.Injective (fderiv ℝ F x)) (c : E 4) :
    normalPart F c x = c - (((inducedMat F x).det)⁻¹ * coefA F c x) • pdv 0 F x -
      (((inducedMat F x).det)⁻¹ * coefB F c x) • pdv 1 F x := by
  have hdet := (inducedMat_det_pos himm).ne'
  have hs : inducedMat F x 1 0 = inducedMat F x 0 1 := real_inner_comm (pdv 0 F x) (pdv 1 F x)
  have hd : (inducedMat F x).det =
      inducedMat F x 0 0 * inducedMat F x 1 1 - inducedMat F x 0 1 * inducedMat F x 0 1 := by
    rw [Matrix.det_fin_two, hs]
  refine Submodule.eq_starProjection_of_mem_orthogonal' (z :=
    (((inducedMat F x).det)⁻¹ * coefA F c x) • pdv 0 F x +
      (((inducedMat F x).det)⁻¹ * coefB F c x) • pdv 1 F x) ?_ ?_ (by abel)
  · rw [Submodule.mem_orthogonal']
    rintro _ ⟨v, rfl⟩
    change inner ℝ _ (fderiv ℝ F x v) = 0
    have h00 : inner ℝ (pdv 0 F x) (pdv 0 F x) = inducedMat F x 0 0 := rfl
    have h01 : inner ℝ (pdv 0 F x) (pdv 1 F x) = inducedMat F x 0 1 := rfl
    have h10 : inner ℝ (pdv 1 F x) (pdv 0 F x) = inducedMat F x 0 1 := hs
    have h11 : inner ℝ (pdv 1 F x) (pdv 1 F x) = inducedMat F x 1 1 := rfl
    rw [fderiv_eq_pdv]
    simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, h00,
      h01, h10, h11, coefA, coefB]
    linear_combination (-(v 0 * inner ℝ c (pdv 0 F x) + v 1 * inner ℝ c (pdv 1 F x))) *
      mul_inv_cancel₀ hdet + ((v 0 * inner ℝ c (pdv 0 F x) + v 1 * inner ℝ c (pdv 1 F x)) *
        ((inducedMat F x).det)⁻¹) * hd
  · rw [Submodule.orthogonal_orthogonal]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ⟨e 0, rfl⟩) (Submodule.smul_mem _ _ ⟨e 1, rfl⟩)

theorem contDiff_normalPart (hF : ContDiff ℝ ∞ F) (himm : ∀ x, Function.Injective (fderiv ℝ F x))
    (c : E 4) : ContDiff ℝ ∞ (normalPart F c) := by
  have hp : ∀ i, ContDiff ℝ ∞ (pdv i F) := fun i =>
    contDiff_iff_contDiffAt.2 fun x => contDiffAt_pdv hF.contDiffAt i
  have hg : ∀ i j, ContDiff ℝ ∞ fun x => inducedMat F x i j := fun i j => (hp i).inner ℝ (hp j)
  have hc : ∀ i, ContDiff ℝ ∞ fun x => inner ℝ c (pdv i F x) := fun i =>
    contDiff_const.inner ℝ (hp i)
  have hA : ContDiff ℝ ∞ (coefA F c) := ((hg 1 1).mul (hc 0)).sub ((hg 0 1).mul (hc 1))
  have hB : ContDiff ℝ ∞ (coefB F c) := ((hg 0 0).mul (hc 1)).sub ((hg 0 1).mul (hc 0))
  have hD : ContDiff ℝ ∞ fun x => ((inducedMat F x).det)⁻¹ := by
    refine ContDiff.inv ?_ fun x => (inducedMat_det_pos (himm x)).ne'
    simp only [Matrix.det_fin_two]
    exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  rw [show normalPart F c = _ from funext fun x => normalPart_eq (himm x) c]
  exact (contDiff_const.sub ((hD.mul hA).smul (hp 0))).sub ((hD.mul hB).smul (hp 1))

theorem normalPart_ne_zero {c : E 4} (hc : ∀ w, fderiv ℝ F x w ≠ c) : normalPart F c x ≠ 0 := by
  intro h0
  have h1 := (Submodule.starProjection_apply_eq_zero_iff _).1 h0
  rw [Submodule.orthogonal_orthogonal] at h1
  obtain ⟨w, hw⟩ := h1
  exact hc w hw

end Projection

section Descent

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E 2) M] [IsManifold (𝓡 2) ∞ M]
  {π : E 2 → M}

/-- A smooth map of the plane with bijective derivative has a smooth local section. -/
theorem exists_local_section (hπ : ContMDiff (𝓡 2) (𝓡 2) ∞ π) {x : E 2}
    (hx : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) π x)) :
    ∃ s : M → E 2, ContMDiffAt (𝓡 2) (𝓡 2) ∞ s (π x) ∧ ∀ᶠ p in 𝓝 (π x), π (s p) = p := by
  set φ := chartAt (E 2) (π x) with hφdef
  have hφ : φ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := IsManifold.chart_mem_maximalAtlas (π x)
  have hmem : π x ∈ φ.source := mem_chart_source (E 2) (π x)
  have hφs : ContMDiffAt (𝓡 2) (𝓡 2) ∞ φ (π x) := contMDiffAt_of_mem_maximalAtlas hφ hmem
  have hg : ContDiffAt ℝ ∞ (φ ∘ π) x := contMDiffAt_iff_contDiffAt.1 (hφs.comp x (hπ x))
  have hφd : φ.MDifferentiable (𝓡 2) (𝓡 2) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
  have hd : fderiv ℝ (φ ∘ π) x = (mfderiv (𝓡 2) (𝓡 2) φ (π x)).comp (mfderiv (𝓡 2) (𝓡 2) π x) := by
    have h1 := mfderiv_comp x (hφs.mdifferentiableAt (by simp)) ((hπ x).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h1
    exact h1
  have hb : Function.Bijective (fderiv ℝ (φ ∘ π) x) := by
    rw [hd]
    exact (hφd.mfderiv_bijective hmem).comp hx
  let A : E 2 ≃L[ℝ] E 2 :=
    (LinearEquiv.ofBijective (fderiv ℝ (φ ∘ π) x).toLinearMap hb).toContinuousLinearEquiv
  have hA : HasFDerivAt (φ ∘ π) (A : E 2 →L[ℝ] E 2) x := by
    have h1 : (A : E 2 →L[ℝ] E 2) = fderiv ℝ (φ ∘ π) x := ContinuousLinearMap.ext fun _ => rfl
    rw [h1]
    exact (hg.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let H := hg.toOpenPartialHomeomorph (φ ∘ π) hA hn
  have hl : ContDiffAt ℝ ∞ H.symm (φ (π x)) := hg.to_localInverse hA hn
  have hlx : H.symm (φ (π x)) = x := hg.localInverse_apply_image hA hn
  have hs : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (H.symm ∘ φ) (π x) := hl.contMDiffAt.comp (π x) hφs
  refine ⟨H.symm ∘ φ, hs, ?_⟩
  have hc : ContinuousAt (π ∘ H.symm ∘ φ) (π x) :=
    ContinuousAt.comp (by
      change ContinuousAt π (H.symm (φ (π x)))
      exact hπ.continuous.continuousAt) hs.continuousAt
  have h1 : ∀ᶠ p in 𝓝 (π x), π (H.symm (φ p)) ∈ φ.source := by
    refine hc.eventually (φ.open_source.mem_nhds ?_)
    change π (H.symm (φ (π x))) ∈ φ.source
    rw [hlx]
    exact hmem
  have h2 : ∀ᶠ p in 𝓝 (π x), φ p ∈ H.target :=
    hφs.continuousAt.eventually (H.open_target.mem_nhds
      (hg.image_mem_toOpenPartialHomeomorph_target hA hn))
  filter_upwards [h1, h2, φ.open_source.mem_nhds hmem] with p hp1 hp2 hp3
  exact φ.injOn hp1 hp3 (H.right_inv hp2)

/-- Smoothness of a map of the quotient can be tested on the plane. -/
theorem smooth_of_comp (hπ : ContMDiff (𝓡 2) (𝓡 2) ∞ π) (hs : Function.Surjective π)
    (hb : ∀ x, Function.Bijective (mfderiv (𝓡 2) (𝓡 2) π x)) {n : ℕ} {h : M → E n}
    (hh : ContDiff ℝ ∞ (h ∘ π)) : Smooth h := by
  intro p
  obtain ⟨x, rfl⟩ := hs p
  obtain ⟨s, hs1, hs2⟩ := exists_local_section hπ (hb x)
  refine ((hh.contMDiff (s (π x))).comp (π x) hs1).congr_of_eventuallyEq ?_
  filter_upwards [hs2] with q hq
  exact congrArg h hq.symm

omit [IsManifold (𝓡 2) ∞ M] in
theorem dmap_comp_apply (hπ : ContMDiff (𝓡 2) (𝓡 2) ∞ π) {n : ℕ} {h : M → E n} (hh : Smooth h)
    (x w : E 2) : fderiv ℝ (h ∘ π) x w = dmap h (π x) (mfderiv (𝓡 2) (𝓡 2) π x w) := by
  have h1 := mfderiv_comp x (hh.mdifferentiableAt (π x)) ((hπ x).mdifferentiableAt (by simp))
  have h2 := congrArg (fun L => L w) h1
  rw [mfderiv_eq_fderiv] at h2
  exact h2

/-- The last basis vector of `ℝ⁴`. -/
noncomputable def e3 : E 4 := EuclideanSpace.single 3 1

/-- A map of the plane whose first three coordinates immerse, and whose equal values are the relation
of the quotient `M`, gives an embedding of `M` with a unit normal field. -/
theorem exists_of_quotient [CompactSpace M] {R : E 2 → E 2 → Prop} (hM : IsPlaneQuotient M R)
    {F : E 2 → E 4} (hF : ContDiff ℝ ∞ F) (hR : ∀ x y, F x = F y ↔ R x y)
    (hi : ∀ x w, (∀ i : Fin 3, fderiv ℝ F x w i.castSucc = 0) → w = 0) :
    ∃ f n : M → E 4, SmEmb f ∧ IsUnitNormalOn f n univ := by
  obtain ⟨π, hπ, hs, hb, hrel⟩ := hM
  let f : M → E 4 := F ∘ Function.surjInv hs
  have hfπ : f ∘ π = F := funext fun x =>
    (hR _ _).2 ((hrel _ _).1 (Function.surjInv_eq hs (π x)))
  have hfs : Smooth f := smooth_of_comp hπ hs hb (hfπ ▸ hF)
  have hd : ∀ x w, fderiv ℝ F x w = dmap f (π x) (mfderiv (𝓡 2) (𝓡 2) π x w) := fun x w => by
    rw [← dmap_comp_apply hπ hfs, hfπ]
  have himm : ∀ x, Function.Injective (fderiv ℝ F x) := fun x =>
    (injective_iff_map_eq_zero _).2 fun w hw => hi x w fun i => by rw [hw]; rfl
  have hinj : Function.Injective f := by
    intro p q hpq
    obtain ⟨x, rfl⟩ := hs p
    obtain ⟨y, rfl⟩ := hs q
    exact (hrel x y).2 ((hR x y).1 ((congrFun hfπ x).symm.trans (hpq.trans (congrFun hfπ y))))
  have hfi : ∀ p, Function.Injective (dmap f p) := by
    intro p
    obtain ⟨x, rfl⟩ := hs p
    intro v w hvw
    obtain ⟨v, rfl⟩ := (hb x).2 v
    obtain ⟨w, rfl⟩ := (hb x).2 w
    have h1 : (v : E 2) = w := himm x ((hd x v).trans (hvw.trans (hd x w).symm))
    exact congrArg (mfderiv (𝓡 2) (𝓡 2) π x) h1
  have hrange : ∀ x, normalSpace f (π x) = (LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ := by
    intro x
    refine congrArg (fun K : Submodule ℝ (E 4) => Kᗮ) (le_antisymm ?_ ?_)
    · rintro _ ⟨v, rfl⟩
      obtain ⟨w, rfl⟩ := (hb x).2 v
      exact ⟨w, hd x w⟩
    · rintro _ ⟨w, rfl⟩
      exact ⟨mfderiv (𝓡 2) (𝓡 2) π x w, (hd x w).symm⟩
  have hNπ : ∀ x, (normalSpace f (π x)).starProjection e3 = normalPart F e3 x := fun x => by
    simp only [hrange x, normalPart]
  have hne : ∀ x, normalPart F e3 x ≠ 0 := fun x => normalPart_ne_zero fun w hw => by
    have h1 : w = 0 := hi x w fun i => by
      rw [hw]
      fin_cases i <;> simp [e3]
    rw [h1, map_zero] at hw
    have h2 := congrArg (fun v : E 4 => v 3) hw
    simp [e3] at h2
  have hNs := contDiff_normalPart hF himm e3
  have hne' : ∀ p, (normalSpace f p).starProjection e3 ≠ 0 := by
    intro p
    obtain ⟨x, rfl⟩ := hs p
    rw [hNπ]
    exact hne x
  refine ⟨f, transport f fun _ => e3, ⟨⟨hfs, hfi⟩,
    (hfs.continuous.isClosedEmbedding hinj).isEmbedding⟩, ⟨?_, ?_⟩, ?_⟩
  · refine (smooth_of_comp hπ hs hb ?_).contMDiffOn
    have h1 : (transport f fun _ => e3) ∘ π =
        fun x => ‖normalPart F e3 x‖⁻¹ • normalPart F e3 x := funext fun x => by
      simp only [Function.comp_apply, transport, hNπ x]
    rw [h1]
    exact ((hNs.norm ℝ hne).inv fun x => norm_ne_zero_iff.2 (hne x)).smul hNs
  · intro p _ v
    refine Submodule.inner_right_of_mem_orthogonal (K := LinearMap.range (dmap f p).toLinearMap)
      ⟨v, rfl⟩ (Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _))
  · intro p _
    rw [transport, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne' p))

end Descent

end SurfaceEmbedding.ClosedModels
